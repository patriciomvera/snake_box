import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31917 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117024658312331376) (lf 155653) (lf 155653)) (node (lf 92370185240710) (lf 8265096213702441074752) (lf 92370185240710) (lf 92370185240710)) (node (lf 16040730831) (lf 1130534359763107882) (lf 16040730831) (lf 16040730831)) (lf 3219847)) (node (node (lf 1155085) (lf 1035913684658733084) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 15436071014) (lf 3288719399) (lf 3288719399)) (node (lf 15101272279) (lf 7305676339897124077576) (lf 15101272279) (lf 15101272279)) (lf 3195205)) (node (node (lf 12147925139) (lf 864785694911365164) (lf 12147925139) (lf 12147925139)) (node (lf 8120606761) (lf 131948912394330) (lf 8120606761) (lf 8120606761)) (node (lf 1099008066820260036) (lf 792724800862027814) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1026906486276390940)) (node (node (lf 4228128799) (lf 8855446060660679245876) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 1130496975025029142) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454063665) (lf 1035933476740448320))) (node (node (node (lf 1597575) (lf 7822230220953321111580) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 8486511185782886891584) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595533) (lf 1130512371275055172) (lf 132505178595533) (lf 132505178595533)) (lf 3293453)) (node (node (lf 647179) (lf 810740300359565352) (lf 647179) (lf 647179)) (node (lf 91882494649641645491159056) (lf 8855446073854818779212) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 745549) (lf 6272586616372495335436) (lf 745549) (lf 745549)) (lf 3277151)) (node (node (lf 10256777031044682629126) (lf 1116987273641672748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 1130485978969063432) (lf 4362592303) (lf 4362592303)) (node (lf 1071983720075411622) (lf 8191327239711350259754) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 92368305733672)) (node (node (lf 10625612834976808796176) (lf 125356808634426) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50033081294923) (lf 1130511268944838682) (lf 50033081294923) (lf 50033081294923)) (lf 2007267) (lf 16107233392))) (node (node (node (lf 10000343173) (lf 8265006121918684200988) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1130534363252768862) (lf 14295916691) (lf 14295916691)) (lf 3211553)) (node (node (lf 2214731789) (lf 11275026472) (lf 2214731789) (lf 2214731789)) (node (lf 434227) (lf 116555346821204) (lf 434227) (lf 434227)) (node (lf 123710025162959) (lf 855765297221861396) (lf 123710025162959) (lf 123710025162959)) (lf 3408241)) (node (node (lf 50029859676187) (lf 116560312827956) (lf 50029859676187) (lf 50029859676187)) (node (lf 1441187619047604256) (lf 1130485979237498892) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1630363545428901930) (lf 864790093830291508)) (node (node (lf 55528088969251) (lf 1035930175722438714) (lf 55528088969251) (lf 55528088969251)) (node (lf 113263322349706) (lf 138003608223776) (lf 113263322349706) (lf 113263322349706)) (lf 2007253) (lf 1008923973604081750))) (node (node (node (lf 1630343) (lf 8486421093999130017820) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 16107044954) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881943) (lf 891787497707929608) (lf 122610110881943) (lf 122610110881943)) (lf 3211569)) (node (node (lf 1543675923) (lf 92367433187368) (lf 1543675923) (lf 1543675923)) (node (lf 417831) (lf 1117010363385856086) (lf 417831) (lf 417831)) (node (lf 15101313232) (lf 8191102050933888303130) (lf 15101313232) (lf 15101313232)) (lf 3359103)) (node (node (lf 837756402512576650) (lf 8265096207105371308084) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235342531) (lf 1130488178797658132) (lf 15235342531) (lf 15235342531)) (lf 69826438324327) (lf 102263641817146)) (node (node (lf 125905424130181) (lf 116561118134336) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062962225558880396) (lf 1130511269750145062) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121032793) (lf 9329164378)))) (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 8855392024062220468288) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 1130517867491098672) (lf 14966972615) (lf 14966972615)) (lf 3293443)) (node (node (lf 81000834017446539126980612) (lf 7084324435803647606824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 136355548954736) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 7305766411889671651336) (lf 16711885013) (lf 16711885013)) (lf 3260743)) (node (node (lf 117110136283283) (lf 7822338316140471222316) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 131949851967578) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820014244) (lf 8781505954281794551846) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116978478823964700)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 1130512368188047382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1657386792259289136) (lf 1116998269764829248))) (node (node (node (lf 1335443) (lf 9150395794262824747036) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 8855473088855513284672) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178579089) (lf 1130517868967493702) (lf 132505178579089) (lf 132505178579089)) (lf 3260687)) (node (node (lf 1187979) (lf 8264979106917989695528) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8855464088253328293964) (lf 106114751766673) (lf 106114751766673)) (node (lf 794653) (lf 7453223273088327909388) (lf 794653) (lf 794653)) (lf 3424613)) (node (node (lf 963857191810515078) (lf 94566456573996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705567) (lf 1130494775062216712) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 8191327250706466537534) (lf 62129454243941) (lf 62129454243941)) (lf 92368305897512)) (node (node (lf 2617548835) (lf 136351925076026) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1130525562596212762) (lf 58829979623499) (lf 58829979623499)) (lf 2023651) (lf 1106046))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 125358553464916) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973385285) (lf 7010393326728413020168) (lf 5973385285) (lf 5973385285)) (lf 3309861)) (node (node (lf 3288473609) (lf 131952670539816) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 8412724220483030745172) (lf 12148170899) (lf 12148170899)) (node (lf 123160269340830) (lf 747680008495218710) (lf 123160269340830) (lf 123160269340830)) (lf 3359091)) (node (node (lf 50031738740763) (lf 125356405981236) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567408) (lf 1130494775330652172) (lf 12953567408) (lf 12953567408)) (lf 15906676941) (lf 98965375369268)) (node (node (lf 55528894341157) (lf 102263037837370) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1130496975964553252) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479) (lf 117657073336406))) (node (node (node (lf 9740061023700435124228) (lf 954848888949997596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571222) (lf 738665112659066888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375413)) (node (node (lf 10403094675) (lf 1080956278002286632) (lf 10403094675) (lf 10403094675)) (node (lf 974871) (lf 1035945570495938646) (lf 974871) (lf 974871)) (node (lf 7181492323) (lf 882790196339834906) (lf 7181492323) (lf 7181492323)) (lf 3473791)) (node (node (lf 2214830107) (lf 954862085505450036) (lf 2214830107) (lf 2214830107)) (node (lf 55531042086981) (lf 1130496974890811412) (lf 55531042086981) (lf 55531042086981)) (lf 110621361578709332567638062) (lf 1026922978950807610)) (node (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 1130522264866586662) (lf 5436465223) (lf 5436465223)) (lf 16712106200) (lf 1117015861950873696)))) (node (node (node (node (lf 1106053) (lf 8264898035527627112476) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 8265105220901695832128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 1130511271360757822) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 6346382602072256233604) (lf 7084360464600666636328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 963882476483821644) (lf 7449600047) (lf 7449600047)) (node (lf 6376087627) (lf 7453376393276635529224) (lf 6376087627) (lf 6376087627)) (lf 3195211)) (node (node (lf 14295408773) (lf 8855392013067104190508) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 1117015861346893920) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731273252903) (lf 8781559997477323096102) (lf 57731273252903) (lf 57731273252903)) (lf 837761898996252712)) (node (node (lf 10671579287) (lf 8265006138411358617658) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 137998776467478) (lf 127008023044291) (lf 127008023044291)) (lf 132507124990160) (lf 13691347020))) (node (node (node (lf 1089541) (lf 837755298638151708) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 1080969472141819968) (lf 7046766601) (lf 7046766601)) (node (lf 1080987069898670224) (lf 1130517869235929162) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162391)) (node (node (lf 1302667) (lf 7822284270745919422504) (lf 1302667) (lf 1302667)) (node (lf 132504104607913) (lf 1035940072937799756) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 7453340366678639755276) (lf 1826911) (lf 1826911)) (lf 3457383)) (node (node (lf 14563844233) (lf 7527136372163099492404) (lf 14563844233) (lf 14563844233)) (node (lf 105565935583390) (lf 1130512367248523272) (lf 105565935583390) (lf 105565935583390)) (node (lf 66527500754985) (lf 909835983359918150) (lf 66527500754985) (lf 66527500754985)) (lf 94564040146951)) (node (node (lf 11476967587) (lf 918836585679126586) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 137999849668640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056403) (lf 1026932874555457612))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 136353669906516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1098997070630109332) (lf 7010438362724686807048) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260711)) (node (node (lf 5436219409) (lf 8265060171711282511912) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 9150593983432754987092) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 8781505945485701529622) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 85232590957989897477251082) (lf 136351522422836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1130511268005314572) (lf 5033730115) (lf 5033730115)) (lf 1957999) (lf 98965375664180)) (node (node (lf 99517413499043) (lf 8855473085556978401338) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082829) (lf 1130514568150859812) (lf 114912724082829) (lf 114912724082829)) (lf 1040503) (lf 126453166162010))) (node (node (node (lf 106507) (lf 85769021243420) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 15033417824) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 7231871349203642138632) (lf 53332287348821) (lf 53332287348821)) (lf 3473723)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 532533) (lf 1035951066443415642) (lf 532533) (lf 532533)) (node (lf 15504007363) (lf 7010510435711887654948) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172)) (node (node (lf 86321998758028) (lf 1008905279020679220) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311491) (lf 1130514567077117972) (lf 125907840311491) (lf 125907840311491)) (lf 16108085478) (lf 102263910383674)) (node (node (lf 8412526037914533249156) (lf 136352327729216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989323) (lf 1130500274902138922) (lf 6375989323) (lf 6375989323)) (lf 69826438225983) (lf 126453166194790)))) (node (node (node (node (lf 1597573) (lf 774704903854850076) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 1080969471202115648) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226540220432) (lf 1130522266477199422) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449)) (node (node (lf 7527046286980775231620) (lf 810740297943646248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 112158642487372) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905947) (lf 6272559594774731063308) (lf 52232909905947) (lf 52232909905947)) (lf 3211601)) (node (node (lf 117110136348821) (lf 963864886713696300) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227823600260169882) (lf 1117024657037197418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805726941383) (lf 1071947978162110502) (lf 135805726941383) (lf 135805726941383)) (lf 963862688562855976)) (node (node (lf 14966579351) (lf 9150449853951027707962) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 1130494776270176282) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132506990543024) (lf 15033491552))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 123158993305676) (lf 97318121808009) (lf 97318121808009)) (node (lf 5704933395) (lf 1130525566220091472) (lf 5704933395) (lf 5704933395)) (lf 3195163)) (node (node (lf 1695903) (lf 864783495888109608) (lf 1695903) (lf 1695903)) (node (lf 1080961228892078224) (lf 9150548947436481200212) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825364451415) (lf 6125012668180596998164) (lf 69825364451415) (lf 69825364451415)) (lf 3457387)) (node (node (lf 14496743560) (lf 8412580087702768582708) (lf 14496743560) (lf 14496743560)) (node (lf 4362592305) (lf 1130525561388253192) (lf 4362592305) (lf 4362592305)) (node (lf 66528037642281) (lf 1071967769371410506) (lf 66528037642281) (lf 66528037642281)) (lf 1116987274916986924)) (node (node (lf 12013854883) (lf 963872580879171642) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 138001863180320) (lf 927853687049044106) (lf 927853687049044106)) (lf 1728691) (lf 112159515197516))) (node (node (node (lf 581639) (lf 136349911810076) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 136353804124246) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232775721031) (lf 675614717875765256) (lf 52232775721031) (lf 52232775721031)) (lf 3260715)) (node (node (lf 11879456905) (lf 963862686348263464) (lf 11879456905) (lf 11879456905)) (node (lf 134152566751396) (lf 1117009264277127252) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332689952801) (lf 765696601867157530) (lf 53332689952801) (lf 53332689952801)) (lf 3473785)) (node (node (lf 6862900449933387776138) (lf 8265060178308352278580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 1130525561656688652) (lf 14161584323) (lf 14161584323)) (lf 62129856929839) (lf 12483387450)) (node (node (lf 95119098552453) (lf 102263037968442) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323533) (lf 1130534359360454692) (lf 130306155323533) (lf 130306155323533)) (lf 16712130791) (lf 131950724382810))) (node (node (node (lf 1155211) (lf 1008892085552283676) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 15301853284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509781) (lf 8191102041038283653128) (lf 123709622509781) (lf 123709622509781)) (lf 3350935)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 991297) (lf 1117018059967332442) (lf 991297) (lf 991297)) (node (lf 1603338648727339076) (lf 7010528451209908797478) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 954848892238331932)) (node (node (lf 10537304204) (lf 1116991671688183860) (lf 10537304204) (lf 10537304204)) (node (lf 125907840311429) (lf 1130488178931875862) (lf 125907840311429) (lf 125907840311429)) (lf 1974385) (lf 918839886428602432)) (node (node (lf 2751782947) (lf 8265060184905422045248) (lf 2751782947) (lf 2751782947)) (node (lf 7449862223) (lf 1130514568553513002) (lf 7449862223) (lf 7449862223)) (lf 1720444884026638398) (lf 126453166358630))))) (node (node (node (node (node (lf 286725) (lf 131950724497520) (lf 286725) (lf 286725)) (node (lf 1035920284480454790) (lf 8412670166292385923136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198023) (lf 1130507971886301232) (lf 13893198023) (lf 13893198023)) (lf 3227907)) (node (node (lf 42334217805837) (lf 1080949679992946716) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 16107044970) (lf 4228259887) (lf 4228259887)) (node (lf 16711885015) (lf 765686710423339016) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 14295408787) (lf 116559775957036) (lf 14295408787) (lf 14295408787)) (node (lf 8120705065) (lf 136347495776346) (lf 8120705065) (lf 8120705065)) (node (lf 1099008066820260004) (lf 7231979452087373643814) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1035913685531148316)) (node (node (lf 6375612447) (lf 9150593965840568942644) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 1130500273559961622) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1657386792662138960) (lf 105560230330375))) (node (node (node (lf 1204363) (lf 810733700873879580) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 9150593972437638709312) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353743) (lf 1130517868833275972) (lf 132506252353743) (lf 132506252353743)) (lf 3162383)) (node (node (lf 647199) (lf 7084387486198430908456) (lf 647199) (lf 647199)) (node (lf 106114751766697) (lf 9150593979034708475980) (lf 106114751766697) (lf 106114751766697)) (node (lf 745501) (lf 7010456379322219577356) (lf 745501) (lf 745501)) (lf 3318163)) (node (node (lf 10671546515) (lf 94566456442924) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 1130488177992351752) (lf 8523358271) (lf 8523358271)) (node (lf 1108012517094375590) (lf 999892582744703018) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080956278874701864)) (node (node (lf 10625756950164884652048) (lf 126456320278586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829174317131) (lf 1130512368456482842) (lf 58829174317131) (lf 58829174317131)) (lf 2007251) (lf 16107266160))) (node (node (node (lf 11074084997) (lf 8412580074508629049372) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134467) (lf 138004682096744) (lf 14430134467) (lf 14430134467)) (lf 3244321)) (node (node (lf 3288473613) (lf 123156577386536) (lf 3288473613) (lf 3288473613)) (node (lf 483379) (lf 1080980466318393428) (lf 483379) (lf 483379)) (node (lf 123710025162911) (lf 693636808134836246) (lf 123710025162911) (lf 123710025162911)) (lf 3441009)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567408) (lf 1130488178260787212) (lf 12953567408) (lf 12953567408)) (lf 16175177957) (lf 12080701492)) (node (node (lf 29140078370853) (lf 102261695660090) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 16845176864) (lf 1679437) (lf 1679437)) (lf 2007221) (lf 1035945571368353878))) (node (node (node (lf 1122313) (lf 918820093004709916) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 16643981402) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 6125057697579801018376) (lf 119311441649815) (lf 119311441649815)) (lf 3244337)) (node (node (lf 1812111379) (lf 1008898682622050344) (lf 1812111379) (lf 1812111379)) (node (lf 516135) (lf 117656200626262) (lf 516135) (lf 516135)) (node (lf 15101264080) (lf 747682207518474266) (lf 15101264080) (lf 15101264080)) (lf 3383707)) (node (node (lf 1286173) (lf 954862084163272756) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 137998641659924) (lf 15235375299) (lf 15235375299)) (lf 61030076833871) (lf 102263910252602)) (node (node (lf 99517413499013) (lf 117660629778496) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062963875027648652) (lf 1130512369261789222) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1693419988264484952) (lf 1026943869671735392)))) (node (node (node (node (lf 548883) (lf 7527028272577902870556) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 9150539929242110165056) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 1130525564072607792) (lf 16040714439) (lf 16040714439)) (lf 3318163)) (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 16107159664) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 7453340364479616499720) (lf 16711950553) (lf 16711950553)) (lf 3293511)) (node (node (lf 12147990677) (lf 8265060173910305767468) (lf 12147990677) (lf 12147990677)) (node (lf 1414164371814629402) (lf 136347898544218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 7453376409769309945894) (lf 1892455) (lf 1892455)) (lf 85771236130844)) (node (node (lf 4228112407) (lf 7822284280641524072506) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 1130514567211335702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192107185) (lf 1116998270033264704))) (node (node (node (lf 1597587) (lf 810733703289798684) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 1080969471202246720) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353681) (lf 1130525565549002822) (lf 132506252353681) (lf 132506252353681)) (lf 3293455)) (node (node (lf 1187975) (lf 837761896781660200) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 9150611993433217990732) (lf 132504104607917) (lf 132504104607917)) (node (lf 696397) (lf 7231871351402665394188) (lf 696397) (lf 696397)) (lf 3359079)) (node (node (lf 10134659209) (lf 102266661453876) (lf 10134659209) (lf 10134659209)) (node (lf 96114251527134608856825886) (lf 1130496974085505032) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66527500755045) (lf 972881980096708670) (lf 66527500755045) (lf 66527500755045)) (lf 837764098019508268)) (node (node (lf 2885984291) (lf 12483280954) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 137999044902938) (lf 58829979639883) (lf 58829979639883)) (lf 2023635) (lf 112159514902604))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704818709) (lf 7305541231908302716936) (lf 5704818709) (lf 5704818709)) (lf 3162407)) (node (node (lf 5435957257) (lf 136350717116456) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 8486511196778003169364) (lf 12550824099) (lf 12550824099)) (node (lf 123160269275294) (lf 7010528442413815775254) (lf 123160269275294) (lf 123160269275294)) (lf 3391859)) (node (node (lf 50031738707987) (lf 126455917625396) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581232) (lf 1130496974353940492) (lf 1581232) (lf 1581232)) (lf 15906676909) (lf 1080962875944468532)) (node (node (lf 88253503491431971867082756) (lf 1008908579568877626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 1130500274499485732) (lf 42336231399437) (lf 42336231399437)) (lf 991351) (lf 123154631229530))) (node (node (node (lf 1188972292932182022) (lf 8265096193911231774748) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390292621) (lf 15033253984) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076770979996205891734) (lf 6272640657369000624136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424565)) (node (node (lf 12013707411) (lf 7822230229749414133804) (lf 12013707411) (lf 12013707411)) (node (lf 4228276263) (lf 1080981566769725526) (lf 4228276263) (lf 4228276263)) (node (lf 15504023779) (lf 8191327230915257237530) (lf 15504023779) (lf 15504023779)) (lf 3539327)) (node (node (lf 15944730714125) (lf 963869282344288308) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 1130500273425743892) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 110621361578709332299202606) (lf 1035930178205564986)) (node (node (lf 6641602578041397330052) (lf 126456722931776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6376005711) (lf 1130525563401519142) (lf 6376005711) (lf 6376005711)) (lf 2056379) (lf 1117015862219309152)))) (node (node (node (node (lf 1138821) (lf 9150341751067296202780) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 1008911876090445888) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1130512370872401982) (lf 62128917192783) (lf 62128917192783)) (lf 3211529)) (node (node (lf 7526974222789667537028) (lf 98967321215016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 8265105227498765598796) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 8781541966586139164680) (lf 6376087579) (lf 6376087579)) (lf 3244363)) (node (node (lf 14295670933) (lf 963864884297777196) (lf 14295670933) (lf 14295670933)) (node (lf 1126004372998078618) (lf 1117019159479009382) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808136231) (lf 936839988938145830) (lf 61029808136231) (lf 61029808136231)) (lf 864783496760524840)) (node (node (lf 12819095707) (lf 8486367067296275890234) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 1130534358420930582) (lf 127008023109831) (lf 127008023109831)) (lf 132507124990128) (lf 14228185172))) (node (node (node (lf 872488965) (lf 837755299711893532) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 1116998269160849472) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728595) (lf 1130525565817438282) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 1695883) (lf 8265006128515753967656) (lf 1695883) (lf 1695883)) (node (lf 132503030800529) (lf 9150666036628746534988) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332690034775) (lf 882782499758440460) (lf 53332690034775) (lf 53332690034775)) (lf 3359083)) (node (node (lf 10067542152) (lf 7822284277342989189172) (lf 10067542152) (lf 10067542152)) (node (lf 12886466718) (lf 1130514566271811592) (lf 12886466718) (lf 12886466718)) (node (lf 66528037642341) (lf 8781560015069509140550) (lf 66528037642341) (lf 66528037642341)) (lf 94567328858156)) (node (node (lf 12013838499) (lf 918836587021303866) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 138000118136864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056371) (lf 1080976070084001868))) (node (node (node (lf 73735) (lf 126454307012636) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 14228111444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098995421161226388) (lf 7231799291609604079624) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309863)) (node (node (lf 9731940489) (lf 9150503887250951602216) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 1008922873220038740) (lf 3557072917) (lf 3557072917)) (node (lf 6510338129) (lf 972859989864153110) (lf 6510338129) (lf 6510338129)) (lf 3408249)) (node (node (lf 85232590957989897410068490) (lf 12080627764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1130512367516958732) (lf 5033746499) (lf 5033746499)) (lf 62129856929895) (lf 864793387331960839)) (node (node (lf 125905692565667) (lf 1035930177333149754) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1130517866685792292) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679) (lf 7114276871))) (node (node (node (lf 221195) (lf 1116978477548650524) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 126459138850916) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 7305658325498614562824) (lf 66526426882133) (lf 66526426882133)) (lf 3522875)) (node (node (lf 12013756563) (lf 837764094731173932) (lf 12013756563) (lf 12013756563)) (node (lf 434217) (lf 123152416637018) (lf 434217) (lf 434217)) (node (lf 15504007331) (lf 747687705076613156) (lf 15504007331) (lf 15504007331)) (lf 10470088732)) (node (node (lf 10537353364) (lf 1026919677798596660) (lf 10537353364) (lf 10537353364)) (node (lf 125908377182403) (lf 1130517865612050452) (lf 125908377182403) (lf 125908377182403)) (lf 131957436235982) (lf 1116994971498381370)) (node (node (lf 8412526040113556504708) (lf 12885934144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 1130507971483648042) (lf 7449731147) (lf 7449731147)) (lf 1720444884563640414) (lf 1117019160754192486)))) (node (node (node (node (lf 1138823) (lf 774704904928591900) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1116998268757950528) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461298487312) (lf 1130525565012131902) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3178765)) (node (node (lf 253969) (lf 8264952085320225423400) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 8412724216084984234060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (lf 3244369)) (node (node (lf 117110136283269) (lf 1008900880974168108) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 136347898544234) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7305766430581369323562) (lf 131407143297191) (lf 131407143297191)) (lf 92368305602600)) (node (node (lf 14966841503) (lf 864793391492759610) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 1130496975293464602) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1666396739890462770) (lf 15033524320))) (node (node (node (lf 2483134469) (lf 7527136358968959959068) (lf 2483134469) (lf 2483134469)) (node (lf 96768366002340) (lf 125358016593996) (lf 96768366002340) (lf 96768366002340)) (node (lf 6107619411) (lf 138002668781648) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 927828394321723526) (lf 112161460944936) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1080969475564863632) (lf 1008922871206723668) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 105784551419033653416149022) (lf 6272586620770541846548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3285391)) (node (node (lf 14496727176) (lf 9150449850652492824628) (lf 14496727176) (lf 14496727176)) (node (lf 4362592289) (lf 137997836943368) (lf 4362592289) (lf 4362592289)) (node (lf 61030076604459) (lf 8781650092559614853200) (lf 61030076604459) (lf 61030076604459)) (lf 94567329153068)) (node (node (lf 15235080355) (lf 8265105217603160948794) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 138001997414432) (lf 927853687049044106) (lf 927853687049044106)) (lf 9224480056518695862450) (lf 1117009264881107028))) (node (node (node (lf 1122439) (lf 10470015004) (lf 1122439) (lf 1122439)) (node (lf 102266058326154) (lf 15033172058) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232641372183) (lf 7010456377123196321800) (lf 52232641372183) (lf 52232641372183)) (lf 3309867)) (node (node (lf 14026940553) (lf 1008898681950912552) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751380) (lf 1008923970718351446) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287299617) (lf 855768595756744730) (lf 53332287299617) (lf 53332287299617)) (lf 3187075)) (node (node (lf 711654513434574986) (lf 8855355988668131672116) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 137998105378828) (lf 15235326147) (lf 15235326147)) (lf 69826572574823) (lf 918836583665713159)) (node (node (lf 125905692598437) (lf 1080966173606936634) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886822541) (lf 1130496976098770982) (lf 130305886822541) (lf 130305886822541)) (lf 16712130775) (lf 136348502523994))) (node (node (node (lf 1269899) (lf 8855446047466539712540) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 15435907174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043093) (lf 747672311913824264) (lf 136903762043093) (lf 136903762043093)) (lf 3522881)) (node (node (lf 46732801187861) (lf 7822284272944942678060) (lf 46732801187861) (lf 46732801187861)) (node (lf 991273) (lf 126450951569498) (lf 991273) (lf 991273)) (node (lf 1603338648727339044) (lf 7305676356389798494246) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 963856091493089308)) (node (node (lf 1302559) (lf 98964502954036) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 137998775877654) (lf 125908377182341) (lf 125908377182341)) (lf 62129856913489) (lf 963875882702389312)) (node (node (lf 6912548903) (lf 9150503900445091135552) (lf 6912548903) (lf 6912548903)) (node (lf 14027448523) (lf 1130517867088445482) (lf 14027448523) (lf 14027448523)) (lf 3162371) (lf 131950724382826))))) (node (node (node (node (node (lf 548869) (lf 136348771008632) (lf 548869) (lf 548869)) (node (lf 126455112851590) (lf 8486457142587358347328) (lf 126455112851590) (lf 126455112851590)) (node (lf 14966972619) (lf 1130512369932877872) (lf 14966972619) (lf 14966972619)) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 1116978477548781596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 16643981418) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 7010555456314998652936) (lf 136904298930389) (lf 136904298930389)) (lf 3211591)) (node (node (lf 99516339626131) (lf 136350985551916) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 8456585306) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099004218327990436) (lf 8191210143922015158310) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85771235967004)) (node (node (lf 2080595991) (lf 1008905281033994292) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 1130507970141470742) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1657386792662138928) (lf 105562445267008))) (node (node (node (lf 1335435) (lf 8264952078723155656732) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 1026926275271098432) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353741) (lf 1130534361507938372) (lf 132506252353741) (lf 132506252353741)) (lf 3211535)) (node (node (lf 647215) (lf 102265856147496) (lf 647215) (lf 647215)) (node (lf 97318390276241) (lf 1008918475173527628) (lf 97318390276241) (lf 97318390276241)) (node (lf 794709) (lf 765688905285763084) (lf 794709) (lf 794709)) (lf 3375461)) (node (node (lf 14429642899) (lf 1008900881645305900) (lf 14429642899) (lf 14429642899)) (node (lf 8523341883) (lf 137997836353544) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720617126) (lf 7305793463174249873470) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116985075625295912)) (node (node (lf 10625756967207516225552) (lf 12483117114) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 50032947060803) (lf 1130514567479771162) (lf 50032947060803) (lf 50032947060803)) (lf 2007219) (lf 16644104312))) (node (node (node (lf 13221568645) (lf 864776897476165660) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 14227816532) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134419) (lf 5534653800828964536328) (lf 14430134419) (lf 14430134419)) (lf 3277089)) (node (node (lf 5435957261) (lf 125355600674856) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1117009263874228308) (lf 12550840499) (lf 12550840499)) (node (lf 123160269340878) (lf 8191048005539336503318) (lf 123160269340878) (lf 123160269340878)) (lf 3457393)) (node (node (lf 50029725442067) (lf 12080332852) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953567408) (lf 137998104789004) (lf 12953567408) (lf 12953567408)) (lf 16175177933) (lf 12080734260)) (node (node (lf 55528357437477) (lf 1080966172667232314) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 138004682096672) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079) (lf 117657073172566))) (node (node (node (lf 9740061023700435124228) (lf 8855355975473992138780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1032282) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 7010501413119470108680) (lf 122609976533143) (lf 122609976533143)) (lf 3260721)) (node (node (lf 1812127763) (lf 1116985074618548264) (lf 1812127763) (lf 1812127763)) (node (lf 516119) (lf 1008923971389489238) (lf 516119) (lf 516119)) (node (lf 6913040483) (lf 7010528444612839030810) (lf 6913040483) (lf 6913040483)) (lf 3408255)) (node (node (lf 18143888236565) (lf 8855392017465150701620) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1130493676355878932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438324303) (lf 1008908577555300359)) (node (node (lf 125906229502117) (lf 12885639232) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 1130514568285077542) (lf 1695823) (lf 1695823)) (lf 16712122612) (lf 1035951068926492768)))) (node (node (node (node (lf 548899) (lf 7822176177757792567324) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 954868682575216704) (lf 2751782949) (lf 2751782949)) (node (lf 16040845519) (lf 138000521297968) (lf 16040845519) (lf 16040845519)) (lf 3350935)) (node (node (lf 112710479126669) (lf 7822194198753371848744) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 16644030584) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454570708) (lf 8781505937789120135176) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342663)) (node (node (lf 14295474325) (lf 954857685043019820) (lf 14295474325) (lf 14295474325)) (node (lf 1414162721943142426) (lf 9150612004428334268512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616135) (lf 891803992664358950) (lf 61029942616135) (lf 61029942616135)) (lf 810740300963545128)) (node (node (lf 6375596055) (lf 7896071256936496496698) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511622) (lf 1130517865746268182) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132507191877809) (lf 105561572507659))) (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1116998268758081600) (lf 7046832169) (lf 7046832169)) (node (lf 1008921229322190992) (lf 138001997692998) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326223)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 8855473095452583051340) (lf 132503030833297) (lf 132503030833297)) (node (lf 696349) (lf 7010528436916257636364) (lf 696349) (lf 696349)) (lf 3408231)) (node (node (lf 14563860629) (lf 837768493851426868) (lf 14563860629) (lf 14563860629)) (node (lf 105565935583390) (lf 1130500272620437512) (lf 105565935583390) (lf 105565935583390)) (node (lf 66528037642343) (lf 8781650082664010203198) (lf 66528037642343) (lf 66528037642343)) (lf 864785695783780396)) (node (node (lf 2886000675) (lf 918836584605384762) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1130534358689366042) (lf 58829979607107) (lf 58829979607107)) (lf 2023603) (lf 1008918475777507404))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 14227947604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 5682272789415183171592) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 3288604689) (lf 11275321384) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1008922871877861460) (lf 12550824083) (lf 12550824083)) (node (lf 1008928926440472734) (lf 8191210135125922136086) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424627)) (node (node (lf 85231410240267290920763402) (lf 12080463924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1130500272888872972) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 1116991672695062580)) (node (node (lf 99517145063587) (lf 1026922976736215098) (lf 99517145063587) (lf 99517145063587)) (node (lf 5167996941) (lf 1130507971080994852) (lf 5167996941) (lf 5167996941)) (lf 8523800679) (lf 125353654517850))) (node (node (node (lf 756683911430455428) (lf 1008892084881145884) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 131956428636256) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 6494001586253917896712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359035)) (node (node (lf 14161191059) (lf 810742496966901804) (lf 14161191059) (lf 14161191059)) (node (lf 4228177943) (lf 1117010363788755030) (lf 4228177943) (lf 4228177943)) (node (lf 15369789635) (lf 91266444738592) (lf 15369789635) (lf 15369789635)) (lf 774704907143184412)) (node (node (lf 18143888187405) (lf 8265105214304626065460) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 1130507970007253012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132507192058063) (lf 102261695397895)) (node (node (lf 8412526040113757855906) (lf 12885770304) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449747535) (lf 137999850209318) (lf 7449747535) (lf 7449747535)) (lf 2056429) (lf 123154631475296)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1035933474257322048) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 1130514569895690302) (lf 62128917192781) (lf 62128917192781)) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 7527082322370501181480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 1008918473160212556) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586635) (lf 909801898499457032) (lf 6107586635) (lf 6107586635)) (lf 3260747)) (node (node (lf 99516339626117) (lf 8265105209906579554348) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 9150666050922397696102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118798918) (lf 972868785957175334) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 11274616839)) (node (node (lf 14966579355) (lf 864793390150582330) (lf 14966579355) (lf 14966579355)) (node (lf 963883583311200390) (lf 137999044313114) (lf 963883583311200390) (lf 963883583311200390)) (lf 1085498367919390896) (lf 14228217940))) (node (node (node (lf 1409359877) (lf 8855274910680699322396) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 116561923440716) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 138002266128458) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 1302663) (lf 864783494545932328) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 963886874530332756) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701915) (lf 909804097522712588) (lf 69825498701915) (lf 69825498701915)) (lf 3391851)) (node (node (lf 118757323341960) (lf 864790090541957172) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819316894) (lf 1130517864806744072) (lf 12819316894) (lf 12819316894)) (node (lf 62129454227497) (lf 999910174930747466) (lf 62129454227497) (lf 62129454227497)) (lf 1035922481624170540)) (node (node (lf 15235063971) (lf 954865381624414266) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 138000520839200) (lf 113813212455107) (lf 113813212455107)) (lf 1859795) (lf 1117004866834595916))) (node (node (node (lf 188423) (lf 10469851164) (lf 188423) (lf 188423)) (node (lf 94569476931722) (lf 14362034262) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070629994644) (lf 7453160220494521352200) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195179)) (node (node (lf 11879456909) (lf 954855486019764264) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 1117009263874359380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510338081) (lf 1071939182069088278) (lf 6510338081) (lf 6510338081)) (lf 3424633)) (node (node (lf 87421711769747) (lf 7822338320538517733428) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 1130514566540247052) (lf 13356277955) (lf 13356277955)) (lf 69826572574827) (lf 864793387331960843)) (node (node (lf 125906229436579) (lf 1080966172667363386) (lf 125906229436579) (lf 125906229436579)) (node (lf 130306155323589) (lf 1130525563267301412) (lf 130306155323589) (lf 130306155323589)) (lf 974951) (lf 9060565082))) (node (node (node (lf 352267) (lf 85770363420700) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 131956697071716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769431) (lf 7453232278088559411208) (lf 66526963769431) (lf 66526963769431)) (lf 3244351)) (node (node (lf 14161240211) (lf 837764095804915756) (lf 14161240211) (lf 14161240211)) (node (lf 991285) (lf 1117015860944044122) (lf 991285) (lf 991285)) (node (lf 1876069) (lf 7305766427282834440228) (lf 1876069) (lf 1876069)) (lf 10470121500)) (node (node (lf 10537353356) (lf 98963160776756) (lf 10537353356) (lf 10537353356)) (node (lf 125908377247941) (lf 1130525562193559572) (lf 125908377247941) (lf 125908377247941)) (lf 16108085454) (lf 12886007872)) (node (node (lf 8412526040113757855876) (lf 7822338327135587500096) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989319) (lf 1130511270018580522) (lf 6375989319) (lf 6375989319)) (lf 1720444884563640382) (lf 126452897923174)))) (node (node (node (node (lf 1204359) (lf 7084360458003596869660) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 105561572720704) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 138001460822078) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195149)) (node (node (lf 385041) (lf 8855247895680004816936) (lf 385041) (lf 385041)) (node (lf 91882494582086001678942224) (lf 8486511192379956658252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 794715) (lf 5682272791614206427148) (lf 794715) (lf 794715)) (lf 3342673)) (node (node (lf 7822230220957683957892) (lf 1026915279752085548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592315) (lf 1117024657439916144) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846534) (lf 7453340383171314171946) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1026913083346157608)) (node (node (lf 999903581552459926) (lf 116560715481146) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466157489704943750) (lf 1130500273828397082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023669) (lf 15301959780))) (node (node (node (lf 4630814725) (lf 7822284264148849655836) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 126457528238156) (lf 92919873962120) (lf 92919873962120)) (node (lf 14430150867) (lf 1130534362313244752) (lf 14430150867) (lf 14430150867)) (lf 3277083)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (node (lf 1080969475564830864) (lf 1026937269984641108) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 105785658228184424664121374) (lf 7010456383720266088468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309935)) (node (node (lf 1269787) (lf 864790092957876276) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1130534357481406472) (lf 35738356162593) (lf 35738356162593)) (lf 1630363545429098570) (lf 837768496066019380)) (node (node (lf 8338730055520019054755) (lf 963872583295090746) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532298) (lf 138002265882656) (lf 113263389532298) (lf 113263389532298)) (lf 2040053) (lf 117657073041494))) (node (node (node (lf 1237127) (lf 8265060165114212745244) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 15301640282) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 7305604282303086018568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391789)) (node (node (lf 14027202705) (lf 92366091010088) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 1035945568885227606) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025179345) (lf 6272640667264605274138) (lf 123710025179345) (lf 123710025179345)) (lf 3219847)) (node (node (lf 837756402579759242) (lf 918833288486420532) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13624729795) (lf 1130534357749841932) (lf 13624729795) (lf 13624729795)) (lf 62129856897071) (lf 918836587893719098)) (node (node (lf 99517145063557) (lf 1116994970625966138) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062963875027697860) (lf 1130500274633703462) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577781975) (lf 136348770959450))) (node (node (node (lf 1400971) (lf 9150593952646429409308) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 131956831289446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564384981) (lf 8781397851398063046664) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 8265006130714777223212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362510377) (lf 1080990361923141722) (lf 4362510377) (lf 4362510377)) (node (lf 1603336999258325028) (lf 765703203097755686) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1008892087766876188)) (node (node (lf 2214846491) (lf 8412724202890844700724) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 1130493676490096662) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856913457) (lf 105562445135936)) (node (node (lf 88859811084653856798556166) (lf 7896161332227578953792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 1130525563669954602) (lf 14027448519) (lf 14027448519)) (lf 3187075) (lf 136348770959466))))) (node (node (node (node (node (lf 286731) (lf 7084306414808068325404) (lf 286731) (lf 286731)) (node (lf 126455045701766) (lf 954868681233039424) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 1130514568956166192) (lf 16040714443) (lf 16040714443)) (lf 3285391)) (node (node (lf 81000833945388945089052676) (lf 85770363551772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1032298) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 792708308187611144) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 117108525670547) (lf 11543756844) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 1117024657037197402) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003074083391570215076) (lf 855775195645329446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116978478555529244)) (node (node (lf 4228112411) (lf 1116991671688314932) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (lf 1657386792661942320) (lf 1080969471201902599))) (node (node (node (lf 1597579) (lf 8855247889082935050268) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1035933474525855808) (lf 7046766629) (lf 7046766629)) (node (lf 123709085556881) (lf 1130514570432561222) (lf 123709085556881) (lf 123709085556881)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 837761895707918376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833321) (lf 8486529206778466173004) (lf 132503030833321) (lf 132503030833321)) (node (lf 794701) (lf 855760899175350284) (lf 794701) (lf 794701)) (lf 3391845)) (node (node (lf 14429708439) (lf 1080958476085968940) (lf 14429708439) (lf 14429708439)) (node (lf 69823216705583) (lf 1130493675550572552) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 8191246185913173721150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116985075893731368)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (node (lf 58829040083011) (lf 1130517866014703642) (lf 58829040083011) (lf 58829040083011)) (lf 2056439) (lf 16644137080))) (node (node (node (lf 10000375941) (lf 9150449837458353291292) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 116556688998484) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926440472734) (lf 82470351667222) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3482023)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581246) (lf 1130493675819008012) (lf 1581246) (lf 1581246)) (lf 16175177901) (lf 963869285632622644)) (node (node (lf 55528894308389) (lf 1116994970223067194) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436448843) (lf 1130494776941264932) (lf 5436448843) (lf 5436448843)) (lf 8121147495) (lf 1117010364661170262))) (node (node (node (lf 1188959098322862084) (lf 9150503880653881835548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351106279510458404) (lf 125359358771296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9076798002144061571270) (lf 8191093033839028895752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309873)) (node (node (lf 10134659219) (lf 92367433318440) (lf 10134659219) (lf 10134659219)) (node (lf 319511) (lf 9150593984532266614870) (lf 319511) (lf 319511)) (node (lf 7181475939) (lf 7305766421785276301338) (lf 7181475939) (lf 7181475939)) (lf 3441023)) (node (node (lf 18143888236557) (lf 9150539922645040398388) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (lf 69826438324271) (lf 1008908580441292858)) (node (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1130517866820010022) (lf 5436465227) (lf 5436465227)) (lf 136905708437720) (lf 1080987065200279648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756690505345335324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 963875879414054976) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 1130534360165761072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3482023)) (node (node (lf 112711552966797) (lf 8264916056523206393896) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 9150539935839179931724) (lf 7449468967) (lf 7449468967)) (node (lf 6376087635) (lf 882780300735184904) (lf 6376087635) (lf 6376087635)) (lf 3162443)) (node (node (lf 12147925125) (lf 8265096202707324796972) (lf 12147925125) (lf 12147925125)) (node (lf 105015911276699) (lf 1117015860944126048) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616103) (lf 909818391173873702) (lf 61029942616103) (lf 61029942616103)) (lf 810740301231980584)) (node (node (lf 6375858207) (lf 864793389076840506) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1130525562327777302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507057660081) (lf 105562445430848))) (node (node (node (lf 7158066364012550996100) (lf 7527109337371195686940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 105561572851776) (lf 57727649128457) (lf 57727649128457)) (node (lf 1080978823360118928) (lf 1130534361642156102) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195157)) (node (node (lf 1695889) (lf 7527136365566029725736) (lf 1695889) (lf 1695889)) (node (lf 106114751733905) (lf 9150621000632472748108) (lf 106114751733905) (lf 106114751733905)) (node (lf 630813) (lf 7453250294686092181516) (lf 630813) (lf 630813)) (lf 3424615)) (node (node (lf 14563860617) (lf 105565196386356) (lf 14563860617) (lf 14563860617)) (node (lf 12886466746) (lf 1130507969201946632) (lf 12886466746) (lf 12886466746)) (node (lf 62129454243881) (lf 1071961172301643838) (lf 62129454243881) (lf 62129454243881)) (lf 954857688331354156)) (node (node (lf 11208532131) (lf 8486421110491804434490) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 137999715434528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056419) (lf 1008918476045942860))) (node (node (node (lf 13221666949) (lf 10469720092) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 131955623329876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109380) (lf 6124994647185017716744) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227943)) (node (node (lf 5436088337) (lf 7822338313941447966760) (lf 5436088337) (lf 5436088337)) (node (lf 837768498751226002) (lf 8855446078252865290324) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609909481630) (lf 855766399552307222) (lf 122609909481630) (lf 122609909481630)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 131953475846196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1130507969470382092) (lf 4765294659) (lf 4765294659)) (lf 1080994217999302828) (lf 1116991672963498036)) (node (node (lf 125905424130211) (lf 1035930175990972474) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724082885) (lf 1130512369127571492) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663) (lf 126452897726554))) (node (node (node (lf 1138699) (lf 1035913683048022044) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 7010510420318724866056) (lf 1777753) (lf 1777753)) (lf 3391803)) (node (node (lf 10403111059) (lf 7084387488397454164012) (lf 10403111059) (lf 10403111059)) (node (lf 7986470951) (lf 1026943867054456922) (lf 7986470951) (lf 7986470951)) (node (lf 15369789603) (lf 107759119400992) (lf 15369789603) (lf 15369789603)) (lf 837755301926486044)) (node (node (lf 86322065875085) (lf 963869284760207412) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1130512368053829652) (lf 117111747289283) (lf 117111747289283)) (lf 131957436235982) (lf 102263641948218)) (node (node (lf 8412490009117514285188) (lf 131954281152576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302214727) (lf 1130534359494672422) (lf 5302214727) (lf 5302214727)) (lf 16779215084) (lf 1117018061242564708)))) (node (node (node (node (lf 1335429) (lf 7895981168451274506268) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 105560230543424) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502292496) (lf 1130517868430622782) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260681)) (node (node (lf 7527046286980976582794) (lf 7822230227550390878248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695672361) (lf 1117004865827717196) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107521051) (lf 1071931485487693832) (lf 6107521051) (lf 6107521051)) (lf 3178833)) (node (node (lf 117108525670533) (lf 963864885371519020) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 1117019159881777254) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563847118798886) (lf 999890383721447462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 11275427880)) (node (node (lf 12819095703) (lf 8855301948771138011194) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 1130493676758532122) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507124760752) (lf 1138778))) (node (node (node (lf 2483101701) (lf 837755301054070812) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 13690945612) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107603027) (lf 1130534361910591562) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 1695879) (lf 9150449844055423057960) (lf 1695879) (lf 1695879)) (node (lf 864788446778294416) (lf 8265105231896812109908) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 69825498701911) (lf 5682272796012252938260) (lf 69825498701911) (lf 69825498701911)) (lf 3441003)) (node (node (lf 14496743572) (lf 8265006135112823734324) (lf 14496743572) (lf 14496743572)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 66527500738601) (lf 8781650089261079969866) (lf 66527500738601) (lf 66527500738601)) (lf 94567328989228)) (node (node (lf 11476983971) (lf 8265096210403906191418) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532354) (lf 138001460477984) (lf 113263389532354) (lf 113263389532354)) (lf 1859763) (lf 1117004867103031372))) (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (node (lf 102266125508746) (lf 123159664394326) (lf 102266125508746) (lf 102266125508746)) (node (lf 1761367) (lf 8191029983444245594120) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 14026940557) (lf 8265096200508301541416) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 9150666041026793046100) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018385) (lf 747682203089240090) (lf 53332690018385) (lf 53332690018385)) (lf 3449251)) (node (node (lf 102815008792731) (lf 918833286070501428) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 1130517865075179532) (lf 13624713411) (lf 13624713411)) (lf 62129856929871) (lf 864793392365174842)) (node (node (lf 99517413531813) (lf 1116994970223198266) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724033677) (lf 137999715991588) (lf 114912724033677) (lf 114912724033677)) (lf 974935) (lf 9329000538))) (node (node (node (lf 614411) (lf 8412724189696705167388) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 136354743648356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769429) (lf 7674593206973476683784) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 837764097147093036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532521) (lf 123153758814298) (lf 532521) (lf 532521)) (node (lf 57731139018789) (lf 7453340379872779288612) (lf 57731139018789) (lf 57731139018789)) (lf 954848891969896476)) (node (node (lf 86321998758028) (lf 1080962874132348980) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 1130534358286712852) (lf 117111747289221) (lf 117111747289221)) (lf 16040902862) (lf 12886040640)) (node (node (lf 1368103) (lf 918839883140268096) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1130512369530224682) (lf 7449731143) (lf 7449731143)) (lf 1720444884563509310) (lf 126452293746699)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 8412724209487914467392) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573325) (lf 1130534361105285182) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 385035) (lf 9150395800859894513704) (lf 385035) (lf 385035)) (node (lf 91882494649641645491191824) (lf 1008918473831350348) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 745557) (lf 6125012663782550487052) (lf 745557) (lf 745557)) (lf 3408215)) (node (node (lf 1237015) (lf 94565114265644) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 1130480481410842632) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720846502) (lf 8781541985277836836906) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035920282600914984)) (node (node (lf 53330676293661) (lf 12482986042) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (lf 2056437) (lf 15436177510))) (node (node (node (lf 9463472261) (lf 864776896402423836) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 131955086458956) (lf 96768366002312) (lf 96768366002312)) (node (lf 14295916739) (lf 138003608305758) (lf 14295916739) (lf 14295916739)) (lf 3178785)) (node (node (lf 1140957193) (lf 117659019165736) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1035944469373599828) (lf 1466419) (lf 1466419)) (node (lf 105785658223678075989245982) (lf 765693303332274196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375473)) (node (node (lf 32437673631771) (lf 112162266251316) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362477601) (lf 1130484879725854732) (lf 4362477601) (lf 4362477601)) (lf 1630363545429098538) (lf 864790093561856052)) (node (node (lf 1351717) (lf 1008908577555562554) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 138002668584992) (lf 112163810721930) (lf 112163810721930)) (lf 2007269) (lf 1008923970718318603))) (node (node (node (lf 1368199) (lf 8412634117704157593628) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 868442) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 747672307484590088) (lf 122610110881991) (lf 122610110881991)) (lf 3178801)) (node (node (lf 1204243) (lf 1116985074618417192) (lf 1204243) (lf 1204243)) (node (lf 134152566636692) (lf 117654858448982) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101313240) (lf 7010510430214329516058) (lf 15101313240) (lf 15101313240)) (lf 3416479)) (node (node (lf 837755303000948874) (lf 954862083089530932) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161600707) (lf 1130485979774369812) (lf 14161600707) (lf 14161600707)) (lf 69826572574799) (lf 102260621656071)) (node (node (lf 125906229469349) (lf 112163071557696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062963875027697804) (lf 1130507971215212582) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2039929) (lf 9060728922))) (node (node (node (lf 1663115) (lf 1035913683316555804) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 136354877866086) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930391) (lf 7010528434717234380808) (lf 136904298930391) (lf 136904298930391)) (lf 3178821)) (node (node (lf 10537312403) (lf 864785693569187884) (lf 10537312403) (lf 10537312403)) (node (lf 8120705077) (lf 126452293746778) (lf 8120705077) (lf 8120705077)) (node (lf 1603338648727093284) (lf 8781415882289246978086) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 1026906486007955484)) (node (node (lf 2214846487) (lf 1008905279691817012) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 1130494776001740822) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856716849) (lf 1026926277485690944)) (node (node (lf 127004935774371) (lf 954868680159297600) (lf 127004935774371) (lf 127004935774371)) (node (lf 14966989007) (lf 138000118644778) (lf 14966989007) (lf 14966989007)) (lf 3195139) (lf 9329164394))))))
set_option maxRecDepth 524288 in
private def p31917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18dc300807903ea17ac2d985a70b3e0b64154832f066a0a8c05c819b032608046208bad005a0f0461b849b11320bd42f288de9bf7142c1c74df9866e0682154c6371bee017c5ec8601055208241128d47167937de5f785eb066a065c1738b929bb30a8c03646378c0207d412e85eb04da09bc6008c0f00ea09fc31b817b0336065c6208b93178a370402a80cd1bb22fbc1098dcf1beb0cdc1974dd98c6e05ec30081f504da300403a826f181e09fc0cd8c411b82065c5c98055178a033405386230bfa197c05a825d035e376414d8df3841208026eccbc50c0207d41378dd89bab00d403246378c0207d413786078bd636ba300c6010162377a300cb5d03ea37cc5e280c100e217b43008c0104f618dc6ef80b50336065c0c98c4117262eb40b380551b82375430380a7050e2fbc34ac233040118de2f681f50c0209ec6008b5d178a03046ea80710552007c01481af09322fbc5d68057050e059c6e38b5d03ea2f140148499175a059c3008c010bda09ec0d78bef050e015c01680c11baa01c405c819b032e0f046208b93186e3704072849b0d2918065ae81f51be62f140608dd500e209742f5826904b62f64014802d007612645d68167010a186c2fe86370c020cc405c819b032e0f046208b93186e039424d814e8c0312645ec81f504ba0cdc5ae803b178a03046ea8071175a059c042861d0c0219040d04df38bda37c62f5827904fa37b603e8dec9bdf09f46f6c1b104b50aa60fa85eb015a0cc4154834a9bd716046214d5f8786100c1e983d1185e309461e805907d20d3c6f38c41080a132c26784d108ae357a6f4c6db0d05379e1f480590312029c31186270bfa181434b8687082e12cc1c44695829e029c31c863d8dba18920fac1f51bca300403a8bc51baa377c05680b10336065c0c98c4117262eb46e0881701ca379c06080c7019e2d7459e8c3d007e02541e183d107ae30dc612849b06a2053c1d7863d0d761a526f3c0e500aa01d42f58607014e090c12289d9029a270c31b84b50bfa18fc0d1460781ca01543034dc580ea09fc19f80cd1b89371e2f5833101760cdc1f28dc58342029c6e5863e9b0304ac0b94d47807e01b248ec5eb00f6057240bcdc502ce01e45ae473181ca029c303c6230c4a189c2fe86010c0a18fc31c86330346053c25981208933064c6d042e98c621b6c30841f585d2377c399873103ea379460085b10b4e02b40cd8197032631045c98bad01ca181c61b8403185e11b422d8912860f1b8c36442e98bd6205c19a8dc7123a24a427385eb11ee3794600819b032e064c6208b93175a126c24c830705d214f46a38d810d6d37962f58de380fa095a6b5c3d10779245603f8d6a902f377c2d885a7015a02c405c819b032e064c6208bad178a12e425a849b1b8a30dc20183bd08da205c48a817507a213826f0c6e50d6b1b7c35a4ddf8bd60cd26eec6531bb7029c305862a9bb30cfc6074dd18bd637426ebc5eb04ad07d66ea8bc483db07b400b81f49bab05ec2f5817d02fe2eb45c98dd380f6374607781609b9f0a6c6e6c0a70cbe372e36d86229b93034414d865f0bfa188c05383e707d236fa6e3cdbb0bd617b42d7859f066a02c405c817b0336065c0c9825718822e4c5d68c0100aa03943038c3707820d5c2804607975a2f146e28dc100e617ac24d891f11e6092440c814f02ea05cc31c863d008e025430086070786189434a83af014e0d440678c2507ae30f26e2c16302ca059c5bb8b5d1b87011c0484dc187ea0fc46dfcc2f080630da6dec5eb016a0cd26ddc5eb1b7302b419a4db780be36d60d782009aef35dc2fa4db38b4e167c2f246c58dd21614307c60f0d8936c62f5806d015a03646d7c34b066136b6022806c9b5717142fa8d459a8a178a6d4c019005a07aa6d3c0451aa53696069806c9b47077c5544da18bd6367e03d8160923b24742f583350336064c6208493175936762f5857701720cc26cdc5c108f6179a0ddc1b9037616ea6ccc4891b09365e2e085ee9b2b17142fb41b3836600ba6c9c5db0b7a364624185e69b1f01240f74d8d8ba217da6c5c10b0b7a0b1416d4d898b8210f423e810d08a1361e2e082c502260b6a6c2c5bd0bcd1b36366859a9b0716f42ec85e49b031b5c3664d7f8bd60c4c18a82cb04a919ae36b866a9afb0ad405d45a18b5e16842f74d7b8a920dd41ee4d798be635de2c18ab38dc21b8c35f4aaf802a00ac1bf4aad862e2aae03e81b104a9100e03f840306ba0f02554c5c305b12a9e5538aa90a5214cc5574aa9956614ac5564aa795562aa42968aa69aeb192c36d865e862f17ac18b4d738d1235c635d86349adf0b1416c41b5816602dc01741b3836606d42dd4d6d80c2100c1ca4d6b880a0f026b4c5911acf103405d4d6580560d641ad811d05ae16ea2f4c5bd0bd1358e2f589d89ac3016c06c823900d9357e1c484171abb1a0c6adc6db0d2d35661ff8431015a132a6abcb3309362ce26aac5c303be14221dcc07f06ae0ee2264c3fd00c20d541cb44c5899202e42624d5380b6354606d806c9a9f016c1fe839687730f3c1fd83b88b470ff41ca4445888611142dc85a305b235360f481d5005d352e36986a78dbe1a9a6a4c54d0bdd351e273859a9a8b1b446a1c6e30dc1350621f8441005d34b62ab8559014d349e6968d270a26341269fc1b7040d34f64f1847513cd) (ReplayFast.packedGroup 6 0x15d42bb85790a16373432683f517be146c6094a2587f228924ebcdd112522e145db817f00aa300c48f85eb02c20574014801d005603a40bc89cd17e6275c60f8a2507ca0fcc572c3c11829289613f80751c2d275e5db8b850b4e16c44eb8401081a102c60b8c1b09c2304c23684d908b62b924ebc5ed017615d406b8598939b17ac12d492d84b62fca494c92911ff0cdc47f8eb892530d14492c5eb11fe265248bc24311ea0d1448b491f8bda01f403c82790e6d245e1218b9d11ea2e7c2f58eb711ea23fc5cf48f584863abc74d8b9c848703f41218ea101fa23d412185eb065e0cd415182b1032e066c48f8de5124e2ea45cd84b9096a24a448b8925046e120409c492997320a1c326850b0ab615c46fb48f5848617ac49482a3065d090e12188f5173e24b415188fe925b23d45cf8243064a24a247fc31d064a28ba47acdd1068e090c49682a7125223fc18f88f4925b169c121859f0b5e17b44968a2b145e0c945c282e717be08cc2f28503183a28b42998a24925b090c18e88f5970a167c2d985a705ce0bc417c8bdf04660b644c342438b3e16cc2f58d6311ea0a8c4ca8e8f048637441918b8505ce0bc45ef892d04660b62121ceb9173d03f64eb8ea113ae090c2f580fd139a3a9c75d49cd8b3e16cc2d785ed0bd608cc5cb82d90a0627344964ebb96f20b9c5cc49d781fa275a75cc3231ac5275e2cf85a70bd60d1c4ca82f90bca275a121c0fd0c02090a4e6c1c91399090e6b185eb068a2654191824318053ade19c89949d6b0a842bc856e9d5f17ac0c98dae8bef173c25b85f69d4f065c19a4243867e2eda07ecea704863ad475780fc9d6b3a84759cdd11d630b9c5c24dd7982a0fcc60f462f80f6375a07ecdd11d422e1402a807b04ba167c2d385eb17be3ac45e68235035e08cc59782590bca300c7518bf3019209840328b4f0c2605bc36e8b6d0c5e038407e82f105ea28b2758cdd11d4201ec12e85eb04ae2fcc12f826318062d3c11b816f0265261e2f289869d5f3a841a342439d4e09742f58b9f1bca0cd45cd8e03032e090c5bc82e7173e17ac19a8b9503362ea40cb8b7902f602e41978b9906960ac411982370aea2e5c59181f507f237fa756c1a704b13aae01c80689d530b8c5cc4ea786360c9418e8347145d3a9612f8b969ba306446e840fd80f617ac0b78b6d01fa058c0ae815f015a0054048416f80f617ac0b74ea380f617ac0198035169e2db40b7c0e902de057a750c1931bbd3656161832506151b8637186e11b293a7e5cd853b1749355e6ab8b229d3b16642ba4e9b8526180274cc5af0b4e3a5e29185769d2b100405d4e9384fe0a045ed4e91881a132a747c5eb065d38ae02a8e8d04fe3734715806b16713a3602a806b165538ae1fa83f1166238ac6134e7787ea0fc473b4dc381d212625b1c0ad0162370a59fcb631d1a2cfc0b28b429d1b05b40b38b6096c72d8c5ca816b16893a2e0668b449d1315c42bb857907ca382a738c17b176605f40bf8b9b1ba22e02132c2651ce22d2a743c3f707e60fb41f2805b07a22d5401f8da49c5738ac1e84e8597f2100c5fb4e83877a0f441e18033010d3a061058215164d09961328261179139fe3218e7d8d9e18526eac057042a3752718c5eb00de01cc03a8b9917b6064c7184e739ce601542f5812108ae0cbc19b81a509a213145f5845b096612dc5f18b05080639ee29d8be49cf30fcc1fb8e7797ca100c5f14e7381be0394739466d8dc619b273ac35707c539ce24c8b9887a301fc20183bd16a60f446144a29819a03245924a27944e28a42ad8a2e9ce3097c5a34e6f97ca144c6134dcd9b9a0a72736cbe30a1a2fb2735c5130a1e30b2734cb99174a144c2018ba29ccf03345d84e659a861a92731cc291caa30e2730c4fb060f166c18386a49cbf156c2a98b049cbb035c72dc049012139666c08e4a8c9b01d402b81ad1c72093c32686dd0ca9395e1fe80ba9cab10247164e538aaa2bfa728c17d02ce029c0438e4f8c461b6c30d4e4d80960252725c079007e0242724c5eb13a615544e74e47807e01040bb45fd8066182c03481fd0c2200342fe8683071535ae1fd8d6a9c8b0fcc1fb8c268c1b1a34053860d0c59182e32586530bfa182c308868b1c11380670082850bd6380c5cd8bf717f62cac1fb857f15fa27440a48605814e188c31385fd0c0a18443438e099c1201a2721c0a70716189c720c6cf0d0d38fe13682569c7b015c02c8be29c77069c12d4e39835a07f271bc0cf176935ae03c8d6a9c6b0d4c22d838e9c67144c1c54e319b4238be014825a9c5b11942674e2b80660192714c5af0b4e147a713c3f307ee389660384031809388e29d835309360eca6e8c07b1ba138862018c2a9c3f037c0728499173538765d184031749383606883ed1c19382e70580a69c37010c0364e198dba1982514ca31145615845144e17819a0cfc6e74e15867e2eea709c33f1781384631986cf0c4d383e115822d16753836053857f1c1718ac14f860b0ccd3826002838a9c0f16bc2d3851d0405381629d8b8a9c0701cc03a8b9a9c0303440648b3496cb01e40b181650122011c5b2473180aa1cc26ffc055006e031c6fec065014e372e6e586108c0317ac30046378bd602b46d7460186960cba154c5eb1bf907d62f685eb03ea180403c86371bee0aa413b8dfd836e096a154cdf700be)) (q (ReplayFast.packedGroup 6 0x2f6c317825b04ba00a401681b102be0f045e3816317ca01dc0b786dd0c3a02145a48d9117ba0cf414182211b9d05be3128641014e0c840d040e1813e028473b819317be358c0bd805300ea0a2447240a1806600d45a4816f16cd005605c80b10bd628b400a80a107e20fe41f583f51b823a142bb85750a36309c61483c107a216340158033180a057c130816311b100560c980531bf61a0c36d8611002a00dc0708bb7018e01941148c1c848b0a4460040e185ca2d7a00acb5f032600541728bcc802b064c5af8a2d1d8637ec34486bb0c6a1a1c36786270d061b6c308861b027a0b640ca817b017202d403185ed035e080410382090466005476480770a763b1c2ba851b0af2166420882e5176e038460180c7048a38aa766ca2d0bda15e42c9851b17ee30145dd8c1305120324765c33d0541005605c85af0b4e100c28e80150ae93b261728c14802b17b42cc859f002a02e405885af0bd60ef41e08d6b079e00ac13c850102be07cc760c10b02f137ee5af819300a63b041728dfa9d8b02e4058805317a2100c1e08bcf069a116c1c44dfb817202d40588c1508060f04609802d069a116c6fd82069d8328b45af813d05b2064c760853b1d870b945f94ec196be064c0298ec11d863b142858e351d8e146c1728c129d8f0b9460f4ec5817202d41038577035e2f62761c077145a2d7c0c9817b01723b142bb8077145a014c2858e350a36304c5dd8ec317ed3b1660f8bc518023b0e1448dfe9d8302d40298209040208140d7850b1c6a38245ec82291885382628d8bcf045230b25afc09f027a0b640ca81931ba205ec0298b7f16f62e145c78a2d018e3abc5c080750512029c31186270db61b3c30886871d822e2c29d8b9316be3822760c0b9016a02c4029840307822e24016834d040e3afe285838a9d7b142c1014e098172014c2bb851b0a1638245c44e3b89b210725afc2091ba2027c5bf80b51b6a2df41148b9091eb38ec5fe475587f2370236acbbd08062eea0fccbb304d22eba04fc19303f20bb404f83a7843a30720fcc13d05b2064c6e880530bd62dec5c280c7051a07e41a48df9042a0cf41d38755064a1e321d3cdd116f6064c5c2833d032a2e3c757817b0bd6029c6e7862304ba1b6c317865f17020a84123857911ea266a0fccdd10daa2d040198195171e3abc0c98b85051a2dec063817b00a63af405386250dba17fc31186db0c7e184430d813d05b202b405885eb00ca08240fc83a702be058c0d08085066e097415b43a79ba22dec05c80b10056037c07483c1001e2d7c5c583a702da021a36acdd1032a2e3c7578193170a0a345bd80c702f6014c75e80a70c461b6c31f861102de2d7c01a80650412083c5be86d512513af603a807117023ae66c88b409d5f0fc41fa8b8b08062e2204fc1930162014c2f582ed1d462edc06380650c22184c36d86dd0c4618c430e80e1013e0a041438c0317e618bc6c8825b04ba2d3c014808502c6057a070c193176e031c0ca8c1b02f6014c7578b6d01c2048422d8c130806305403b8eb787e2029a757c193176e031c0ca8c1b02f602e405880530bd605bc0748b4f02be01c40b180a707e20fac1fa8e83182937e660182ed17051b560b18dd102f62df45bd8df90da93a9e47f89948c7b003c053863d0bfd39fe2f58bcb1bda2fc272dce5b175909a60d882689cb70c146004dcb8782301a346c62d071a19e43464d9180f217ac13582569b1b393c0534d5b814e10746ad86229ac7031c5d84b6197e20c146014a2d80fa0aa2512c0d5056d09a62f5807d04d209624ebce7f0341261e182814c91b3014c05f88d8923f02b415b48d9810a019c73e861e910b0c1412642d38bd60b4a43cc075049919be2b685af0b4e17b4337415d80f617ac15b80ad01aa0574422cda101d205e200ac07b0bd60054026804911b119be28e83fd0b210bf636f866e85a7064c19840fd85a62e7407e822d17550b4e1698b6101fa082417e805b0082036403642fd96460bf45d545e7806600dc5a18483972e035413782b685fb08c407e42d381f203f448f82fd0602179c0b982d3069628b4422848901f6281a169c0f901fa247c18085e702e60b4c5cb88850906122c2628ba912522cfc4438871096a21e2494c079125122160b987fd110a2cfc494c0d504de396a2f3c0f90b3e169c2d884510bce2b5407d81731109247e07c85b30b3e0b6c4a649178b3e16cc16d465b8cb6003c351860891eb374405c81950aea239e5c785f1172523960538dcb00cd237600a803f11b305e40af42d985b223fc492831b068d22ae2c685748dab02b446e82b685b31b542f582d9065e2e7c3c2859f0b6617ac45588d905b50b6616c80fd068e08246de8ddf0326065c5bc82e71b6a2e6246ec26f02f10b662cf85b305b222aa46cc1010216057a455c0fd0b3e169c17d82f3130d1b5617b80fc8ce71b5c36a464d973e37445c240fd8bd603f445588e70c9a0c6c18f86728c9b19346ef80fd11ba239c0c9819b175212d425c88e311b222d624084de8c9b03f43268673868e22d2326c5eb01fa22ac4738d9511ce23742cf85a70ce619f43758d8d05f212e44728d9111b103f62f580fd048623d448f89171ba224a46018b8500aa2edc0bf89d70172065460d864d17e6096c154802d17be0f041408c1500ee0fc470b464d819a01d413f8a25183e) (ReplayFast.packedGroup 6 0x289a0b4c621032e07e41a483f9002a05ec03a816917322e7c5ca8b9d035a085419e8a2683f30fe446d801502f602e4058805303f20b645cc8d631c062e6c74f80a70a76100c1e086271cd22e8c1a686cf0d0e0e2a6b1c01502f602e405a80b100a617ac12d8d9104d200b40d38b43172e01c41078d2d0a16144c1cb8ba283f30fe446d817b00a601cc05386230db618440b48d6317623b740fc4d6387f2236c0bd805300e6029c31386cf0d0e05a45f086290d761a8431186db0c22186c3108197002a02c42f58eb91dca3ba42f88ee709362fe412b8d9104ba358c5aa4ee980e602c42f58bf304ae364412e8d63169d3b9e46d817b017202d42d785a7097e115c7738bf70a3e0e6a773c0151b2209a40ba887502ce3b745a34ee597be2f945ed85f1093636440ba8b4902ce21d275cc3f911b605ec0298073014e189c367868702d22f8431486bb0d4218840cb85af0b4e0e1c2938eb917be2f9426ac5f10936135425e4eb987f205ec0298073014e189c367864f0c461b6c30d80b10bd6144c741825b04ae364413481a704ba07f41078d63168d3a0e5f98bf90be2126c57f4be1817202c402985eb073e0f04016834d04b62f6c7198e8482d30fe446d817b00a601cc05386270d9e1a1c31286dd0d2218e431186db0c3618840cb80b9016216bc2d3816908060ef41e0852707860d3475c8357082235ac7728be11dce2d4c0b38e8297c301cc5f08b490072059c0434ee780a638ca772c0531dc93ae605880b90c42065c1fc817b00a601cc05386250dba18e4348816907820d3420186270d9e1a1c75c8ee5976238cc5dd4eb98ac6188427080b10172065c1fc817b00a601cc05386250dba18e434886290d7619dc0b483bd0786188c36d86970c3617ac75c85f1060a0cac4e989cb033e1364741851317cd3ae660b84d9082d05a603983f902f619d47578c15093614ec0b44eaf8bd617c41828493139119d62f58675176d377629d89c291b718840cb8563002a17ac06380c9017e032c5ca8bb717822f145da8b45177e36446b58bb30ceb2ef4182853b0936270a310c563111e00540bd80b100a617ac5bc8b7f171e01cc33a8eaf0c422e0412d802d03622df410788db17260a3c6ee8d2d019202fc75c8b829bbb02e405a850b0a260e5c5c448db911e00545bc8563171e02c405c85eb0c422e0412d802d07822e2c24d8b7f03622df410782571d5e19d4039817b00a615dc2ba850b1dca34b41408b830b1a0a9c5bd8b8d09c2136446d4d2d9bba07f2310c88f0ac62e3c7578b7f0cea00545bc807302f602e402982871a5a2e4c2bb85750a1618840fe86530d4618ac0538ee58192032c5c1858d171934b64478b7f050e158c5c78eaf002a2de4039817b00a634b45c5849b0a762dec06380a70c4a1b7431c869102d30ecc0058169029d34b633a80b90162014c20183c117120d34289838b0d161a8c329821903f9158e447819916fe158c310c21d1721158e447819903362e145bd833b111e06645bf8675002a2de4039819b170a0a345bd80c702f602e4029862103fa142c2b1857717062e4c2898b8908062e2c1f980a70c46189436d86dd0c3619547728b81060a14ec12945638cea00545bc807316f6031c5c2817b00a60a4c1a489251aea2e4c2b18a268ceb02c42f581a7035a096c5c0462180a6223c0cc819b170a00545bc8b7f16f6031c039828d02f602e4329864b0d461b6c315865f0c4237e41a482a1124a15e46968575172518860cc888f16f6031c00a8b7900e62dfc0cd8b85051a05ec02986530d4618ac053864f0d9e19d432b8621017216bc2d38ee5170206b4182832b04a615945c985770aea16342918b8d08060f9c5c54ee5802a06645bc807316f6031c05885eb04ae364412e8d6316813b8e1f983f70da93b8629d8bf2944f0a3c02980c9014e188c31386db0d9e197c32782a103fa15e42a9850b144d35d614080b90aee15d4285857903fa35d41504edf84b62eca767c19b176d223e173888e8d971b7c365859a9ce7087461f4e31835a0c145b3c25d0499223e4478bb091c717ac18e8323139122a62f58a1d064a263a447c01502f602e405880530bd6031c767819b05ce2e647188beb1cee3b7c197888f17de22a415188e317b6096c6c88269005a2d240ba8bc70782059c1128be50936203a471ce310516029c31186270db61b3c31f86331ce522a673b817b016217ac12b8bdb05161cc40b1816502ce2d9c5b18b48911f2fac05c80b10bd615d4155858d05622fb412b8be709c208c45ed84d9111e22a412388e29dbf18047674edd80a6083c01b80649d9f0b9c7674edb9cfa198a76cc0e500e63b540a645fb802a2e7c0728073018e05ec05c80b50162014c03386110db617ec318800f02420d3422b83c1182a0d4c1ca8c12925b02c42f581a7035a24b276bc3d701253b5631d86390d9e1b74319864102423b4e0d18ed188ae13442624ecf85ca2f7a715c037044a01926b1c0331ac537ee28585769ac7059c0424b5f980209a45ec47bf8aee303a241c48317390c862d385b100ea01c403b8bb316962fe474284031ad6116c23684e117f613643df416f851209fc601401596be06540c9801505ca306a070c0b907de0fcc6158c410143146c2bb409f8a7630ca00ac09f032605ec05c80b100a617ac00a8d6317be2ec473b80a101c2))) (q (q (ReplayFast.packedGroup 6 0x1b5400a8e0302f6014c2f685eb0cc6157c5d68c011cb6158c4c7899504f208ac6e78dc9075630f46b58c368abf00540b48a2d1c0605ec029855e8cc700540b48a2d1c0605ec0298c1f0abf155c1158dce8aaf155c2af8a2e8cc302e42ba8661183e15f460e46618532249414c825d017215d40b48a2d002a05ec05680530bd619844c7899b0aaa2eb4600881704c22d746218581187a37146b583ab186d198605c8575002a05a45168e5b048e15f45ff461982d20a7c3008349145a17ac30c833f1462265c5158247064a2fca30cc169145a02e414f85750c021b541a4801502f6014c19f8e030bd6382c51889971456159472d8c1e853f17b414f859287f3391461783ef186d0e7660d819917090a7e1fc801502d228b4701817b00a617b42cc829f0c3209fc130866303360e745ac86611ad6184461986db01c2188c053466380c6383c330829f0c32098413f85ed02d2166405c85770af200545168e0302f6014c30886150db61b3c3118663014e3b3476583ef169e35ac60a466180a601aa30cc16907f215e4516806317fa2ffc0cd8199045e1b545f98b811d963b6c746429f8bda05a42cc80b90aee146c1fc8579002a28b4701817b00a6205413c8d6b053e2ff45ff8bf717f2066c11783ef0daa373214fc5ed02d21664516881504f235ac05c85770a360fe42bc80151c0605ec029827f0cc2066c30c829f067a2e8c5d283ef1c1519860b480b90aee146c00a8a2d1c0605ec029839d185630cc1f78dcc853f09fc2f681690b3228b440a82791ad615e400a8e0302f6014c2f583490c320cf41828e0b053e263c4ca86630cc20eac36786dd186a185432a822f049a223e0018068902b05a42bc8a2d0bd63a6c1a486d50c320cf44778325120118660298c1d045e0a74333806b0d4618622b1c33d060a23ba1fcc169145a005405c85ed0ac60fac1fc83f107ea2f846e08e850aee146c2cc8c271ad60f440ba827902ce098440a45638af200540b48a2d1c0605ec029839d0c02158c36ac16f05062fca310c0a71b9a188c36d865f1d962fcc12f8bcc8ac7029c31186db0cbe0cfc150439d80c6383a0b4c01502f602e402985630c42065c0b485750af20e7436a8b9917622f7c5f58e7700e6031c05386230db6197c4478bdd1d9608bc5f6488f8daa2ec40638015173201cc1ce817b00a6158c5f58e77014e188c36d8697017205a42ba85790b1a38ec5f346d5873a02e40b485770a16158c00a80b100a617ac44786d517522f0403980c71c3a23d47198c0b067a35d40d381ad17ad38ce05c85750aee16bc2d3858d0a4630e420183e71865387636a85631ce523d60bd80a70c4e1b3c32780b10bd634b471c88f497af096c5fe46d5873a02e40b485770a1600540bd80b100a617ac5eb86d5172a031c5f08de704b600b40d383c11a5a01dc5d24de79c062e6c0d68d2c97c30fc41fa8e1c8dab2f5c1ce80b902d215dc285857502f6014c0398be11bce388469683f107ea1b52710c0c901962ed42c68bbe9bcf02c42f581a7035a3b7a5f0c07317ae223c1ce80b902d215dc285857502f602c402985af0b4e17ac0638523070e100c5f081a7000606b412d8e8507e237f25f0c5791a5a07f41f583f10c9630c436d858d0cbe3b2c6034bd7911e05a42b18015042a083c10e8bc31756303405c85750aee16bc2d385eb0b1a148c5eb84e11876100c13484d9186a2ffc24d8a27860a26fa447c39d017205a42bb850b0c42065c2b1888f02f6014c3268bb7125a306c03980c711b60e9c69648db87e20fd460a88118806304a1cec0b902d215d431081970ac6223c00a80b10bd620441468281050e19345db8c1b17e6300c12b8d910b1a0a9c60e8175169e138460b821d0739204605c81690aea18840cb8563002a02c42f58b9917622f7c5f5828905062f6c5ee82571b2209a42c682a717da05d45a48bc709c22f9c114839d82ce136440841698c42065c0b481f983f20a3c1488bde83f32fbc1468c1e82d3236c31081970ac600540bd80b100a617ac0b48bef175a2f1460f8c411b8201cc05386230db618440fc8c0104b606c476e8bd883f300545d6807302f6014c6e080a70c4a1b7432a8639017202b40588305035a093412e8817029a05440058001093630dc20183bd185e0f0c7288b5d1ad6379c61e416991b618840cb8563002a05a45f58c1b175207e45fe8305073a0fcc1fb878d9c4230ca1cec1f917fa06b400a8ba900e605ec05c80b100a6029c31286270dba1b3c32a868704a614ec6198403078230ac1a68e3283f300545d4807302f602e405a80b100a617ac12d802d034e06c41e08bd51866083c1f98d2d0a16144c1cb8c2a82d3236c310819702f6014c1fc81f9069205a43c68073014e189c367868717c20e745d88bdf17ca2f742f88a269d730cf450e439d9d720e7410a820f1cfd3ae60cb8349016217ac0d381a9125a096c73f85f117662fe4513c33d093628721cec3f902f6014c03980a70c521aec35086230db6197c0cb83491a5a144c1ce85f11d72289c5de849b11c50e7628583f902f602e405a80b10bd630546098bf31806126c12d8257005a09741ce829d08ae156c25f4eb98be2289c19e8d6311c5289e03983f9143a289c6b1c49b180d1e36310819706920fe400a817b016217ac5cc8b9f172a2e745cd85f1042a0cf412d878d034e) (ReplayFast.packedGroup 6 0x29c31186db0d2e18fc05c80b117f62ecc5188bfd093613645fc841716cf0f0c1de4b65976605945b44b51894600540b48a2d1c06198c0bd805305d2091405386250dba195431c8b51060a054c102c00b0012093412e820496a3058c00a8169145a380c331817b00a60ba412280a70c461b6c308829f1766059c5a589291c562f22572c3c3082d28be0d58b668d2b014c09044d5835e1a520e0c01502d228b4701866302f6014c1748245014e18a435d86a10c461b6c31f8a2f18462d946008bf917662b9426a83530c4a1b7434885ff0c461b6c33f86110cc60a7c00a8169145a380c05680b100a6058c0b2892916d22f24023803716a2024c5fa83c3075e0db403481450382003a5b2c2e9145e308c00a8169145a380c331817b00a6091405386250dba195431c83051b8a093412e8b6500160d4c0a68bbd02c605940b38b7116c62d526e2c2e9002a05a45168e030cc605ec0298245014e188c36d8611070e02d40d380031c0e3706104806896cb0ba45178c23060a081600a8169145a380c331817b00a60ba412280a70c4e1b3c34386250dba18e431186db0c220a7c05680b50716142c1028209046601a40008033006e05345d78b65168d35ce02980a70c4e1b3c34386230db6184401c834f1ab70e2c034850b041208124d0c053002e00c44d04c2382d228b400a8bed85b23a7c5d64bd796aa2d7424d8bc38a760eca5a8c0ad01623b5a26aca3109aa2ff2518c01502d228b45cd817b00a628c2572c169145a2ecc00a8b9b02f6014c5a5817502ce21d45fe8a3183322e0476c831d034121d62f8849b10e909161448244945f198c174801502d228b4701817b017202d40588053077a0f041e78d6b078628bc6008bf5052226f40534a2f8cc600540b48a2d1c0605ec05a80530512029c4de8ba116a200cc7288bb8937b189c36786870c461b6c308834d005a014c01c80690716082475e49a180d20824101469d974200e4033466385d20e1c0b48a2d002a05ec02983f707ea0fa41fc8bad180207d46208c3d1ad6307c0cc8b5d060a2f145c981671db10ba614f8169145a00540bd80b90162014c2cf85af0bda17ac2ba858d05d20fd41f783e918722fec5d38c3b1862066c0cc83bd07822efc60b8b8d06ae0c142808c2307c63b644d0816309ee24a45e942e9853e02e42ba858d0af215dc2858169002a28b4701817b0162014c174866317fe30ec14480a70c5a189c20c86cf07861a1c1de838b06a630d2331c2e9017215dc285801502d228b405880530cc61a741c5834d06a60f045de469d9c0605ec34386cf0c4e029c33cc2891765198e02980b1017205ec0b48a2d002a380c2bb850b05d218b42ba85790cf21a7420e84d10cc61a1c34486cf0d76189c31a80a705122e6c5fe8199098a2e04492c45712030394090466380a60e341c5845706a61314331469d8cf20ba414f80b90aea16342bb850b002a05a45168e0302f6014c61c8bfb174e06641828289171a18141148ed917a6058c0b3892916ad19e602980b1017205ec0b48a2d002a380c2bb850b05d218b414f85750b1a15e471d8bfb051208c4302462d8d361a7436786790d0e18b41c580a7069a0d4c14483c117f11a367018b9b174e0a242fdc4d91ab50ba614f80b90aea16342bb850b02d20e1c00a8a2d1c0605ec2d385eb0b620ba416c8b9f17362eac5d3819703362e54270846d16f22ea411884d908b6181412489ba85d302e42bb850b02f60ba460e819703362e443468c3e85d317ec47a8bb702f6014c0cb8b7b0462039422d806b05d2048247acecf178117ee14f80b90aea16342bc85770a1605ec02988f50962066c1ce8c1701ca17ec1c586830d121b6c35d86970c6a107476881208bf7001400685fa91eb02e42bb850b00a623d4118806b0c221b6c341838b06a6198a47ac29f017215d42c685790aee142c0bd80531202065c47a868d81ca1a32480c0b90162305c26c841d0d361b3c343838b069a0d4c57248f5853e02e42ba858d0af2014c5c684d9046210740358e7d0d351a3602988f4853f0a7c3468601180523d622d81211ae60e32346c169145a0a7c5f88015173a02e42f685eb060a1a347138c0f0aea02842cc8c0507de301c6b58bb502ea2d34416c16710591a360b48a2d053e2fc400a8b9d060a02e42f5868d180a100c60380a1181e205629d849713851efe1448305001600340a983ad04a51a3600a8169145a380c14f8bf1051205ec02980a70c4e1b3c34380b901623034346838b069a0d4c6e5468d8172142c28687be8cc3116c2f889bc8a3708bc302429f8d1a0a0c05c86610aea17b40b485990aee146c285829f002a28b4701817b0bd62e545d98bc317760c14117860507de2ef46b58279168a0984478460580a61812346c66102d202e42bb851b0a160a7c00a8a2d1c0605ec0298ecf17662edc5dd8bc104fe065c1fa8b7b014e116c3464661853e18045db881502d228b430086d5053e0054701817b00a617ac5e28ee3014e189c5ca8bb306921b3c182899b132a1a1c29d8660902b0a7c3008339176d198677180b90162014c2b08bbd08060f043308bba8cc702e405880531866100c1e08c2b0cc30d341c54619880630ca2afc169145a2fcc00a8e03017202c402980370356003c127834d0a762b9214fc33f053e05a405c85750c020d2430c8661145a)) (q (ReplayFast.packedGroup 6 0x17c41e184bd09a213642168bfa9c0b05ec05680b102c637fc40b8e0518262edc201816502ce30545b68b4f0a76011c1d883c3012538162f583050cc627244e18403013f17c404f4817978a307c40b830504ba054c004824c9bff2fcc5d98bfd180217c425e819f068e28724decb8f09362e2a102cc41093636fa0a5c1c102d205ec05c8205033606642518a3102962d444c384030142375c1828df51b8226f26facb9307e62e2a6e0c0531db1261e0cc819b038200540b48a2d1c0605ec0298bbb1712261c0728ed496a328b45fb80a10d3528c651882890516304c0508c1e946328b45f98bf7014209120a5c4a3040a06640cd81c1002a05a45168e0302f602e402980a70c4a1b7431c8655130e100c0508a2f0296053400480e504a638145c9414b840a128c51786270d9e18cc31186db0c7e066c258817b02960c146fa4a2f8c461b6c31f819b02d228b45f98a311765261e5c48bf7182603944c349bd9dc62f12301c6cf0c051a6e74283f3180118560b181c1053e00540b48a2d1c0602e4029857701422eec5fb81670cc62d4c32b89290d9e382430a4677848a3912331c163177605940b38b6f16a624a45b18a2f179d0cae0b48a2d1d862e02102c1c1053e00540b48a2d1c0605ec02985eb040a3714195819d0abe07d414580a70c461b6c31f86630cee2e1c5e046778cc605a451681c1040a0054195819d0abe07d4145829f1b8a380c0bd849b0cee100c5de8731171519de0e0801502d228b4701817b17761cc45c44663802a05a45168e03053e07046e2817b00a60814195819d0abe07d414580a70c4a1b7432a8163028e198c4de8c2a8cc7051c0b1801502d228b4701829f038237140bd8053040a0cac0ce855f03ea0a2c05386270d9e18cc34386250dba195424d866308062ef45c5816502ce2dc45aa892916c609745a84663893605140a3817b017217ac5dd8b89184e1a540b383d1096612e420884e11395157e14f81690382371405c80530142157c616869b04621b3c30ac61500d50cae0b4829f038237145168205002a380c0bd8053032e0ba41828289014e198c31186250db61b7434b86390caa157c0a6800100120934129825d065630ac6208403013d0cae00a8169145a380c0bd8053014e18a435d86770c461b6c30881c1053e02b424d8dbf0be20cac19b8dc1056d371605c8b750eaa30ac070861896eb15d4050858d18560fac614466382c605a451681c1040a065c1748289060a0054701817b00a6029c31186250c521b6c36e86bb0d2e195433b855f0cc630ac62089bd9782100c0b2816718662dd45ac853b16c60974128466385d20a24182849b1b7e17c4195833b1776100c33a455f83820a7c0b480b90aea02842bc858d18562eec71d8c2885d3304c60d840309363052102ce8509362ff20e0c01502d228b4701817b00a60ba433181c1175a2e6c102828b014d07060e082e902d228b42f58e070abe270c4de819b17e6307c715853b182926f670385eb0abe270c4e48e2305d20e1c00a85af0b4e06740fa85610a3a27022afce071c4607040bd80530abe26f40cd8ecf1db22e124dece230cc60ba400a8169145a380c0bd8053033a07d44de80a7051638cc0728b80937b157c6e280e51379157e711866305d205142af819b1c6637fa703ce0f1c46070433182e9002a05a45168e0302f6014c7398e8d014e39441c385a70b6211b40ce8e0703e93a3600a8169145a380c0bd80530c46189436d86dd0c2218e40a78e778002019a739ce0f1c46070433182e9002a05a45168e0302f6014c0a58dc5014e38cc728c19b1c8b2fcc1458c1e9c6705a4516801502f602e40588053033a07d41458b8117fa116c24d869517f218d41e086bb069a1a241c44dc5838205ec31186270db61b3c31f86331b8a12c40cd8df59d9e0e7476986949b8b189c36786330c461b6c31f8e23038200540bd85eb033a37145c3cdf5034126f6711866302d202e405a80b1171e126c5c583c1137a0d5c5c34e238382198c174801502d228b4701817b00a6047c0cb839d17e6307c14580a70c4a1b743488e2b1c463052715c01502d228b4701866302f6014c0e082e9183e2fcc14580a7017202d40588e1d878226f41ab8c109c1f051c0a1855f03360ba42af81f5032e0e1c0b48a2d0b4e16c42368dff1c0f0a2c5c08bfd08b62b7c2b38ae29bff157c0cb829f02d2058c0e08663002a28b4701817b00a6029c31186270db61b3c30886331b8a059c6e4869508b62d644948bd51b9708946ff4dc980a62d044948e2b16f937160bd805311ea2dec5fac45b0241157e0b181c10cc60ba414f801502d228b4701817b00a62fcc60f8bb7051605940b380a716da2d3c312892916c61b745e6825d0bfe19542af41c18cc60ba400a8169145a380c0bd8053048a029c0e0820491cf380c2f58bf51392054c07288e697eb396c1828b8117fa17c422d84be96a300540b48a2d1c06093412881ab17b22f5429d8ec4840b198c1748169002a02e405a80b118460f044de8357174107060e0801502d228b4701866302f6014c1748245014e18a435d86a10c461b6c31f8b51040a30045fd8bb317ea28c45fe85f109b212f2102cb51002a05a45168e030cc605ec02982e9048a029c31286dd0caa18e4182820502992fd65a881c1002a05a45168e030cc605ec02982e9048a) (ReplayFast.packedGroup 6 0x2d624edc5ed0bd610442bf859513b615844ea4eeb8a3630fa761c403188230ac1fb828b00a6029c31186db0c4e1b3c34386250dba195434b8015170e30e47618e0f0a1a30fa761c28b00fe0d3400683bf04a60f0c761855508310cae71984931882388c2018c2b07ee01cc5fe832b1d7a306c0c38eea86570cac7114eeb80fe0272774cbeb188216bc2d385eb18563b9e2938edb8a26273a75ec0151bbd0e9675e8085074a05160a2800e9d9f098476d45699d9e15fc2b48ee580fe014c57285531dc92b9603f805315c93b9620e841909660f0c1c4834d077d3b7e2a98a8695cb383c1c6834d09662b941df4edb96ce3af276ccb87177d3b5e00a85eb17be0cc419b81a117612e1e03f8b869dab0d5c769c0d507c52e1e1fd80dd170e0f02767c05300fe12e425a8389082e0d341e183be9d8f15542ad8e49028e21fa60fc1f5183d3b160298bef181e309410a8eaa9d8717ac4d5432b80fe00542f580bd019202fc065832b04b6007c05d83fb181236445ab4ebd806602224e9c62b0d461af461b828b0eaa0c142f883fd184e30dc4e985790ad63a362868c3493a717ac4ec85af0b4e276c2a9851d13a539ce61b85af0b4e17ac2938e6f13a5272e61885eb09c22ef426c89ca9ca3014c2f5807d0552096c5f2801f005a069c0d8828f17a2083c696850b072e39ba726c2e317c938ce00a84931c4601fc2018407077a0f0461583c3069a38cc61c8e4580fe101c1e0802116c72d8c2ba4e3387d2032c2ba85770af2142c20c8d5d1c1d38ae06483ef0a35388e24984971865388610e8d2c9c3f0f9c02983530715383e029838a9c130974726409d80a617ac154825b17d606c4146809d17a9381606480bf1699372e34b84189b930854696476789b21d9a395c015080215d42c68a2f1b921cac05d805f00c23a62395cc070bda17ac3954a2f8bd601f412d801f145d1cae03c8b5504f209843954dc9980e2fe418d85ed0bd6035c5de83491b8b2d5413c8dc184c2158a5b1c07f16c60ef2517c5ed0bd601f412b825b017606c45174d6387d6032c029841d09660e32611cc3107d6052a5dcc5750af20a825c3c02101752d8e21480ba8c6f035431b4a2f81ae09f24c3c5eb00fa096c01684070781052e02985eb17f230c403e82a90196052a47ac4010b5e169c03e82a91d2d052e12d8be503620a345e8809d814e083c01b86271cfa01a200ac0b9002a052c06480bf019602745ce8b43174e35ac4558c228d1f115c09046758aea0284602858d18511986620845b1725196e2d885a7070e11b45f98b8117fa300422d85f115c5157e5ac8d6b187115662f5866089ab2d746b58c3c86572ff45a58bfb093635ac5fc41c18b1a2d346058d6b1ac505a65f8858d17f502760a580cb017e031c0b48a2d17662d145df8d6b177a07045e2853b013a0c6c47a849b14bd02760a580c7017e2d140658bbf1ad62ef40b48a2d176607045e2853b0bd62edc04e830506a2270c5dc83a507ae26c204ec14b018e02fc5a280cb177e35ac5de8169145a2ecc0e08bc50a7603245da809d002a380c05a8bb70cea0c145e0819916f6039419584d5175d0cae02980370356196c12941c18296031c05c8e210ae9052e0b48015017207040a58ba308060284611429f860a054a0a5c14b038200540b48a2d1c0605ec05c80530bd615640cd81991462157c14f898708060cac34786390dba18940538df51bae0c144e489c31b8215945e2468f829e0544072830517090cae05c81690382066c5188015145a380c0bd80530d3628bc053429f8abe15640cc819b0296070405c85eb06560a7c2b384031bea375c18289c9138615947634567985e2eec1fc83ed02ce0f4214fc32b0abe02e40b481c10ab2066c518819902960a7c00a8a2d1c0605ec0568053014e188c31286db0dba184431c86550d22205c2b384030c8203940a98305182a2f0c331c00500cd19065c28b8b0c2b1efc5e1456798260c14331432b8ab2066c0cc832a8abf02e40b481c10ab2066c5188a2d01422fdc4c38c13060a18522acc14b038200540b48a2d1c0605ec05c85eb0abe3724518819703ea0a2c5d98b811c3e15640a786390dba19045c3455982d228b46e4855f0172070451881f505162ecc14f8e851b8a052c00a8e03015a02c402985eb02c62d940b38b4b1252011c5b18bc9012600dc11283c300ca184436d868f076215642b3832f05562c226e4c55f02d20a7c0e08dc5029600545168e0302f6014c05386250dba18e43488e05032e07d46e4814f001603945c48b810806372a6e4c01502d228b4701817b00a6029c31286dd0d22052c14f8e091c1e100c6e4800b01ca372e5e18b8a9b93383c201829f1c1200540b48a2d1c0605ec02980a70c4e1b3c31986250dba1a440a58dc916f62ef45e1812108ae388a6e4c40302c600540b48a2d1c0605ec02980a70c4e1b3c31986250dba1a4431186db0c22052c14f81671b921a5422b8e2317862d544948dcb17a1388e05c80b5069a0e52707c16303820a7c00a8169145a380c0bd8bbb1712059c5a989291b962f3a704c163002a05a45168e0302f62ecc5c08167169624a46e58bc89c0b18a435d86a10c4a1b7434886550c72380c0bd80b9015a38140a8814f0016381c1828c13183e100c5e18c149c0f18a435d86a10c4a1b743488bf31d0a2ecc5fe8c01075e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0431d8c05105a0f447878f19010209846df856504f223da416c5ed08220fb474e8dbe8d0301fc195840507820d5c2018c21002a132c1a68021077a0f0c5f1882d1d9a301410a803900a601a430986dd0d02127c1b5482d80fe10141de8403073e04f42d785a70bd636fc29383ed07a230a404084250ace05d441a8ec7106d13561d0832b002a0944202869b060a0a242f683f707d2135431d8e451d391dbe03f84050782008400a84cb077a0c14120831b0bda17ac766876f1ad6109413c8349105a269c4788299131120b609e81750bd62d344168bb48edf0b8c5f344d580fe0cac2028015077a01cc09e85eb1abe13545e2817510590e86195801504a2101426584d1099e115c03f83c106ae0d341de83c308061a6c144818700e6014c05386230c4e1b6c367861b0d2e1a1c1d08c21007218ec602841707a20984044463b80fe0f041ab8021077a17b45c38ed301750e86029838884a31a6c1828187065601cc00a805304a20f9426784cb08ae134449283a1184e018472a8b8b01ca048431886330db61b3c31f863b029a2ef40d28167067a2d546038079168d0e86195869b04a2249400a83e509960c142f583f307ce0e841d589b10ede1dc447f8f0f187a109c05d4f0f8cea0a4c78b48ff8bd61dc43b7801507ca23fc7668f0f1e370bb45f748ff863617ac47f834913293c6618d85eb180a2eec1a4833d13293c5e2f685751e2b10942cc4ecd8b5e169c2bb8b470a452496182838707de0fa41fc872b1861094634d8289030e0cac039801500a6029c31386cf0c66094424b8c271caa10244928b8a985b005426584d1014215d42bb8f11180a30b41178ecc9e27005474684cf08ae014c4808f0e9e230a4c33a85750af21072731ce6317193036029850b1a5a085410e8c0c9e1f30bc72a8b929c43014c2ba85770b1a142c7108c3a9d1b10242068c2e84a31a6c1448251092e01cc0c38053014e189c36786870c461b6c3088e971d1a383a74bc0530cc5094634d828900e6061c02980a70c461b6c34b83050656005474b8251186e10342ba872b099615e46188f0989a21072128c05f0d360a24039818700a6029c31386cf0d0e189436e86550c72188c36d86970c220c1419580150bd61efc7848e1f111e0e2428583c307520f2422b89a10ee20944267825d015e103404a8b5c9d2f0e1c19585af0b4e3c3c61b840d1d2d3c3e34d828900e6061c02980a70c4e1b3c34386250dba195431c86230db61a5c182832b0f7e3c2400a8053111e0e241d4845704a6133c0d6840d17dd3c2600a80531e123c361ff840d1879223e02983891da2105a34dc187065601cc2f5869b00fe10141e0802d111e096c77ec015073e3a141fb83e9180239145fd488f880a01fc1e0802d0bd6096c00a84050996134403f83c1069a0ef41e1839f00a63a1478586830d0e1b6c36786970c4e105c0538bfb1c8a091234dc32b002a37ec77e888f07ee0fe434d8e5500fa0aa46fa8e7985da39e2447cefd0522061c1958073002a014c05386270d9e1a1c319888f145a2fe47838bf71caa10244928b809e0f0d4c7838f0b802a014c784c4cf08ae0e22783ca2d07fe2fec70f850d17fd223e77e829100e6061c02980a70c4e1b3c319832b002a3bc40a2888f1b92125c6138e551e0b0bb45c54dc9802a014c5f18e5508122dfc492c925099d223e1488073030e014c05386270d9e193c31186db0c220e1c1d28be51cde301c10a888f03f90e960398053014e0e945ee822180fa188c36d861100a617ac12d81b1178e00dc1108064874b0d4c03e8053014e189c3678687002a17ac2898e1f071e115c26783ff04b630240d38dc8828b01f40398053014e0cac00a85eb04d2364412b825b04ba007c0d38145168e0e946134b478812133c26580bb08be037427143a58c4a1b742ff86230db6186c0398053179e2d4c01b83a4828b01cc02980a70c4a1b742ff86230db6186c5a380371e062f945a4835302893c0e0298513041e34b25a3c6250dba17fc31186db0c3601cc0298bd1168e0d4c0198145828a0212778c29100e6061c02980a70c4e1b3c343801517f22f6c7808bf71caa3bc2780c01500a60d4c289838f1c3e115c5fd8eff87fe133a77ec32b1bf60054600807d05522fbc77f8efd07f13bfe600807d05522fbc18d81f9030e01cc02980a70c461b6c3088eeb181e38fe10a8e3e9dfb395477ac2ed172538fe03e80530bd601a4019803716ba38fc5ec4eeb8c461b6c3088c0100fa0aa45f78edd16bd37ee0c38073002a014c20684cb09a237ec51680a10aea2fdc77d85791dd61a0c34386db0d9e1a5c313841d014e0a0c0b44dfb802a10347618ef71bf63bd477dcef9184e2fdc1f388f518513be61c383ef07d22fe447a8c309def0a0c1468bdc9bf70054761840d030e01cc02980a70c4e1b3c343864f1dd63bdc6fd8eec9def103477ace551dde3bce5ed8ef185da2e02777c5ed0aea28bc2cc4eed80a617ac5f18bf7180a01f412d8215034e07f2775c015081a133c22b805302960d4c6fd838e82970e1c5fc88f502953b0e20684cf099638ce2d785a70aea15dc2c685231c47117c271432b9c66124c711832b0abe3af460d455f8abe01cc0c383051d85157e05f80cb0abd3b0e620828b080630ac1fb807f00a6029c31186db0c363b0c6058eeb13b630e46b583fb1d9e) (ReplayFast.packedGroup 6 0x198404e826904b6116c5be81a71e062dfa5b2c6270d9e1a1c31186db0c220fa45aac0531ab923c602986250c4e1b7436786390d0e05141c4414b880e061c1f48411010e01cc02985ed09c223c40538289051a052c5f58bdb1762364426c83df16920f2454a48f1880e02dc1f48087002a014c31286270dba1b3c31c8687028a0e24707845704a2196632c851117d6116c5bf4659987e116c5c8432b816e09460948187016601cc2f5802901be039c12d8153029e0c145b24145830e021c039800b06a6054c182814a810f00541958251010e02f406380bf01962edc5a28079177e0ffc5aa4087802a17ac4788daf11e219645168087028a09446098c030806028436a8dd71c9123c600a85eb066a0a4c0a280870cb223c433a80150c7609446eb8ed29c6718fc0d249d581ca1a5232ccebd0cb215440438251182639c42018dd68cb30cac00a81450996133c1288c1f1c661964303c0150c0d19661958251028a005426784cb1c66021c268845700e62f7c6098c03176e100c72a8eef1d2605f460a8b8517e639241d580e5035a1a5431886350db61aec31f86590346051c12948f1802a17ac19a8251028a021c47889d5183e0fb4769ca311c91275600a85eb0142275274ec48108d523c600a825111e2307c1f68ddf1ce307e4724c087065600540a284cf08ae094403980531c23304c72a8b8501ca0614700c0a71c220482478c32b028a0a1230ec5ed1d390a1620880150996133c7118e98810f0cac00a8145099e115c128807300a6021c478861d183e18041fb8c03176e0a140be80a70c46189c36d86cf0c221a1c6aec067000a0e2230ec01504a201cc2f685750aee187428585991c8a371c6ef8c0302de30747158c1491e3021c0a28251065601cc02988f1183e0fdc4ed89af0d0e1b3c31380a702fa18045db49b3869a0d4c6af8c3091e30e1c0a28e98810f0e1c1958015028a132c267825100e6014c2f580870c7623c460f83f90c3a0a2c6e380a71aba26ca6e3c5eb02fa0cd45db4d5d86a6115c02986270d9e1a1c1c4461d945a17ac30e48f18aea16341dbc48109c50a3e1f485750aee15e40a0c50b1ab9021e1c3814504a20cac039801500a63a6460f83f7076e0a3c4ed86870d9e189c053817d010e3b645de408784a20e1c0a28e99183e0fdc0398015076e0a3c029832b13b61a1c3678627014e05040a4817d0d061b6c30d813d0bd60e7c4788837010200cc04383a902ea20ca4edc3f7070e0054267845700a6276c1a683531abe39bc1c64d5f80fe0f02147c28b051e07e45ed8be700fa03745aacdbd0175276e1fb8f0a876f09441c381451d32307c1fb832b002a132c26884cf08ae01cc0298b55076e276c2898dc70516029c0be8bb093b7014c0a2832b002a133c22b84cb09a209441c38e99183e2d541db83f70b4e16bc2938073071a357c3418149028e1b6c053863f13b5371e1c385eb1cde144c03f83c117b600b412d4d5f87ee39246aec38d1aba10721dbc3f7070e188c31386db0d9e1a5c343841707120e341e1834d076e39ba5aac251070e051474c8c1f07ee169c2d785270656005426584d1099e115c039805306a60e2434186870db61b3c31f86970c4e107420b83a913b205240a380a713b70a3c76b49d98af217ac4ec855b1361051600a85eb04a20cac204814513ab0cd46094145802a17ac128832b07fe051419a8c1693a326c44ec855b13a9135631386cf0d0e188c36d869700a60d4c70f83890a26115c5ee84c50afe3c220a2c2510656101400a85eb13662744128832b081a307c26a814493a30cac2028251002a17ac4d983e500e60944195840d183e051414580530292029c31386cf0d0e188c36d869706a6387c1c48457098a134420e855b1dbd13562f584d493670cd460a414584a205144d98a2d0c022fca4d9c32b081a0ffc2f681450b2a094460f840508120f94059813d0b5e169c2f585270d36095c12e83a5029226c428989db17b926c62f58e4913a10e964d7807300a60e946038be5042a15fc6e649af850a0a3c5ee469b80a6018c5f88bdb042a144c700414584a200542f58145145a187619a8bf2828b0944195840d183e101420483ff07ca02cc039801500a616bc2d385270c3a1a6c4d381451b222f6c1478f011ce218320a2c14502fa2d124d3c5ed01020f241ef86988d3717ac5fc8e6f182a095c72483310556274234cc5eb136226cc2b089ae8c3b0944195840d183e0f9405780b7016601cc00a80530292051c34c861d028a36445f98bdb051e371c5d9414584a20cac2068c1f080a0f945a5814516911a66128832b081a307c20283e517f22f940a2c28f0289187601983530792021c30f861d0d9e1b743438699111d0946195801504a202f406380bf01962d1403c869b11fe23dc5dd8bb11caa26961768b7a91ff0ffc2048c288d37094406380bf01962d1403c80c9176a20dc18280bd002a1a6c47b88f11ad62efa47bc05f01751a6e19584050d3523c61c385af0b4e17ac74c8527177a2f145d8853b1db50e866188c3d0a760e8241bcbb31b222d1241acb571b222fea416cc011b222d7234dc251019602fc064832b0bd60ffc7868c3118122d5c6c88bfb0d030c1426ac53b13490e861c385af0b4e17ac7738be684a30cac00a85ed0bd61a6c120830504a20e7c03f8403080a0ef426583a109aa)) (q (ReplayFast.packedGroup 6 0x24a45a947df802a133c22b805311ce3c4a1d9c0870b5e169c2f580b307fe102420684051e1a23fc5f38c310a4e144c57d89c115fe14ec18f85551de2285457e82ab04ad027e0c3814b010e01cc00a83b31c42027c5f58be717de17c406e87df10eb1f8405d409f830e01cc029814b076638840fc80a7010e17ac72f8387080639dc43a83051386027c4e4487588060e1c030818700e6005471888751ca23a12718cc3917fa0374718487580c2021c00a85f10fc202ec09e80dd01aa20d45df817502ce21d273bc18700e6014c05386250dba1a4432a8639010e17ac61e8eeb1b7e037418281ad0f7e0ebc3b18151049a0f0c041816304ba025c5ae4e5f83f2052c04380150b5e169c2f585271e12397c28987cf15f6270457f83050be215545fe8ed715f9397e31286dd0caa18e40c3808700e630f477580dd060a205e40b81509c43005474c857500c2163476b8be717f60a340d68e208767061c0a5808700e6014c2f583b303f2029c31186db0c2239dc72f83fd18722f9c61e85f113920c145fd82691dba2f4a73bc0870b5e169c1c385271cee2fac7698bee9cef021c2f58e771d27144c4e0832515fd39de0c3807300a6029c31286dd0d22195431c8087188230f477583fb13a60c14724c7bf1c470544708c4af075d0ece0c3814b010e01cc00a8053080e10042058c3118722f9c6148353051a029c31286270dba1b3c31c8687050a38d41c78b8d074f115c19542858a2230ea0a5c14b074e0f941f483ed07ce0a146df43a7874e2f7c0a5808700e6005402983b3099e132c142845709a207e460f8e110b5e169c1c3888f0a26149c3418aff15f61b6c2aa869708390ece0438073081210342028c13183e305428983531c3e39c434286dd0d210e9e0a58015074e0fa41f683e71d8636fa1d3c14b082200541d384cf09963b0c0fc8e23076538c603e80ba8767005426784571d8601cc0c38053014e189c3678687111e189436e86910caa18e431186db0d2e184426584d117c630bc20b83c30766309c610c07f07790ece043807307660f245e18b531b222fda447c05311cd0e9e0c3814b010e01cc0298409081a10140fc80a70c46189431386db0dba1b3c34b86910d0e0e9c5f18be517de0d4c724888e874f01cc0c38053014e189436e86910caa18e431186db0c2210342048405010e0e9c6138c2107660eba1d3c073030e014c05386250dba18e431186db0c22021c1d383050c0b39dc0a943a780e6061c02980a70c4e1b3c3438eeb1de2144c13486051c3e083c5e8414b810e01cc029814b1c620fac7498c1b17be304c0c480610806305478081f9183e029c31186250db61b743088691074e39c2780c0150aea15dc76b850b17e60a1c77343eb87d60f9c3c64e93830e38c4043807300a63c040fc80a70c521aec35082e31d253c262d785a70bd630ac61785270be22bfc4e48b050fbe154c1828b091dae2fda780c087002a17ac74c85750aee01842858ed71e0235745ed4f01830e01cc1468ee78432000e02980a70c461b6c3088069000634b276bc5eb00fa095c15680ba9c63052c043807300a602cc1f28e311836304c0c48403081630540fc8c1f014e188c31286db0dba186c3488e71000a3b5c5f98ed98a760f1c1d84ed78bd6364412b8b4f04ba0f240444e7197860ebc5f983c91b222d3a1d3c053000a0e9c0344e3187ca052c043807300a6061c71881f9014e18a435d86a11cbe39c476b4e978c4a1b7432a8639030e01cc6df8eeb0f7e3a5a76bc18707ca3a4e5f58bef0be212f426c8bb09ce3100c31286dd0d22021c7388e971d263b4e2f88a649d27061c1f280b3010e01cc7494e978c4a1b743488639030e0f9405780b3010e01cc6df8eeb075e0c141e183c5079205446128b5d02c6012c0494e93813a30cc5e18bfc9ce3188c36d861100a6001410c80689cbf02cc04385af0b4e17ac6158be3185e149c2f889c9160a2bfc182855317ee2c241348257054e2f3c10788e09c63061c1f280b300e617ac203840b184e2f8c14680a70c46189436d86dd0c3618e432a869118420ebc00287bf17ee364412b8b5304ba0222610c28d015e02cc03983c3078a0f246108b531b22012c5fb8e3101290ece0c3807300a600143df806917ee083c1348bce8297021c03980530b5e169c1c383e902963a640fc85270766306c5ef8c1f0312144c0538aff15f6188c31385550db61b3c34b8687083a12dc47343b3870e052c74c81f907d201cc02981870766029a724cbc3079236be5ed8d9116913576182899e944f17c457f43b387d20e1c74c86270d9e1a1c31286dd0d22188c36d86970c22021c51383b300fe0ef41e083c3069a106472f8e0e87670fa41c3808700e63a5c7078e6f0a260ecc5f58bb10aa638ea513c41109c2021c2f58c41178a3bac26c8a2691cf0e1c1c4838d069a0d4c6af8e6f186d052e1f48387010e01cc02985af0b4e052c60d8bdf0312239c60f81f90a4e144c0538aff15f6188c31385550db61b3c34b8687083a12dc1c648e787d2021c0398053080e30541a988e71c3e2d962888c1c91cf1a1434386dd0d9e1a4431383af014e0f241438251969e36445f9414b87d201cc0298187029607e405386250dba18e45b2845711ce02dc043801504a1239e039818700a6029c31486bb0d42189436e86390166021c09e85eb11ce) (ReplayFast.packedGroup 6 0xa4c0438073002a014c47f86751462029c31386cf0c6628546ae89b310e9285660b8c1f01ba2e1c50a49b38bd626ca43acc0117e62fec2f880dd10e923fe47f829f077223844ea89d31859275660b83fd1825274e2f583050be22722470c29f187a0ff461743b997f60ff45fb429f8802102c6144169802a17ac19a8249013e28b40438073002a014c1dc81690cee029c31286dd0d22274c14f807300a6027c5168249077205a433b80a700be021c00a85eb11c226ce18289c90ec617c405d80dd187905a614980530aea15dc45581690a16305c4d982891c850ee6124809f145a01cc02983b90cf219dc05389d5182e0ffc60d49d58c4a1b7434882490cf2027c516808700e627542af83ff080a3c346e38c308cf310342008c388773092404f8a2d010e01cc00a80530cf219dc05386250dba1a441dc89d397e6305c60f8b871b8e30521dcc07300a6029c31286dd0d2218e4124809f00be021c2f588e1060a27246b9815302a217c4612800b187a0ee470889d291c318a435d86a10c4a1b743488249013e28b40438073002a3bac5fd85f1170e12f45fc8353094e0eba33cc073080e10046188c1717f60d4c1448305014e189436e86390d22388a124c015179e00542f58335049117ee26c87ca8493092404f805f010e01cc00a80530bf628c405386230c4e1b6c367865f0d2e18cc33c88e11aba307c60d8c1308062d1c3ef8c149abb28b402f8087002a17ac61684cf1e2618ec480830513861d8c29d8b47184d240622b805317ee11944808b80985b17ac6158bfd1882100c1828ddd186523860508c2d185519e603980530492027c2fd8a31014e189436e86910c461b6c34b8a2d010e238433c8df491c3092404f80a11e2213645dd45fb8492027c516808700e6005402985fb1aba19dc05386250dba1a4414f8bf3183e371c31d8c14853f189c36786870c4a1b743488639013e28b40438073002a014c2af84cf08ae18ec1c488e100160a7a2afc08700e631045fe855f1b8e30ca6aec09f145a0a3c6ae8c1a851f005402984cf0996115c268828e9abb021c2f5862d9aba2ff22fdc249013e28b402f808700e6014c2fd8677014e189436e86910cf22fcc60f8dc7182a01fc70e45fb8492027c516808700e6014c2ba85790c5a17ec5db4e0f87921eaa2fdc4b1029617ea316c09f049215dc28585750af228b42588411010e01cc02985eb09c218b46ae8bb28c5b136471d87cb0c59092600a85eb066a09226e3c35317852b7e57984b715bd198e2f589c9137e12dc4dc42498cc609240c383b30812304a124c663013e28b41248677010e01cc02980a70c4a1b743488dc71beb2fcc6098c1f08063b6460a4dc7813e28b4124867700e6014c05386290d761a843318411010e17b42f58e971846356c18289c3139215542c889c49ab72ff42048bf6984728b42f585f1139212f418284d91765198e00a8663179f061c6e34663813e28b41248677010e01cc02980a70cc6189436e8691179e306c60f8405182a0d4c7384bcf813e28b4124867700e6014c05386270d9e1a1c31286dd0c72188c36d86110cc6017c04389d5060a054c00580011ab527565168bfd080a238631386cf0d0e28b47758f0717f1198e124807311c2307c331850d1839198e02980a70c4e1b3c34386230db618443318e0e91c301cc02980a70cf3021c2f58d5d0c521aec35080871dd617c4269c4d30979092604f8a2d010e01cc029840d080e102c1d9824918262fdc61383050512029c31286dd0c7219543488e488767061c0c48c1a8493103404f8a2d00e6014c1d980a7049201cc02983b3014e103404f8a2d010e0c9c0a5c41109b213840a543b3880e103404f8a2d00be021c03980530c4618940a286db0dba142c30886970c7215c44d08579083210741d98c1b17fa30fc182823102a6000403443b38786101c0a2850b0ae2189c3678687015e02cc04380530cf2204460a8c1d06a60f241188389169e12dc1d94811810e17ac4788305096e272233cc3c3080e05142858571015e02cc208808700e62fcc6118bff11e20f2411884b716960ece47082a701290c9e33c8bb68493306c1448bfc829717ac4df8af715e609241938bf2828b189c36786870c4a1b7431c8e1f1c1e051460a409f802a17ac19a8087002a052c04f8c1701ba0ecc1f288ab1bae186440843b38296027c60b80dd010e01cc00a80530766306c5db83ff02fa22ac26781f90c32115c0538c130c4e39543678b850c6627521d9c14b013e305c06e8087002a06241d988ab183e186460980610806285660a88e781761f7e03e8ee10fad186660f8bdf0b5e169c1c385130a4e1f3c3e880ba8767052c04f8c1717be01cc02983fb07fa100460a8c1303f2307c1a985131c85027e0a58087002a061c04f83e50766132c76184d10c32159c2018e551bea238c73c8f130c622f1436d8e328acf0f94043813d07f230a46b581750ace213a30cc015070e0fdc1fc8b8718790ece1f283b30eaa31041fb83f30c323c221d9c3e51d3215d4201858d18720fc4618409f830e052c039801500a6027c1d98ec303f2029c31386cf0d0e18cc3ef89db1b92027c0a583b3030e01cc0298015010e3b0c0fc80a70c4e1b3c34386330fbe276c31186db0c7e184426584d105da239c72a8b7b11c60692473cbbb03463b740b18167179e))) (q (q (ReplayFast.packedGroup 6 0x140008033075e053c5e78b5d0786058c12e809896a305040fc807300a6029c31386cf0c66189436e86910caa18e4043806b0822027c2f68595055218142018c23002a2d442678dc91e263bc423282ed0c81308e1548411013e17b40a0859500d6021c6128a2d0cee20440c38c229023307c6098bf30afe100c4084c2380e6014c05386290d761a8431286dd0caa18e431186db0c2228b4208809f0bda05042ca806b010e04f46b98409185a308c34dcc011cb61a6a6b9c5eb185e2fdc2bf8305138930961548411013e17b40a0859500d6021c30284090766021c03581410822027c2f685950552181420181f9016601cc02985eb184a307c5ef8c150afe08545808dcd0a7609746aec25717e53096043806b0282104404f85ed0b2a181420480b30bd62d4412b825d179e2fbc33a8bea979f01cc0298087042a238c6e74b518822027c2f681410b2a01ac043813d185a19d472d81688ceb15fc2f88b088c0b16bc2d38c2f0a4e2682154c411013e17b40a0859500d6021c6018c05181e19d403e82a917ba18145b38b5118152d9e00a84cf08ca37e25a8c0871da5181604f807d05522f741208291030e021c03980530bd6102412d8e7f1816069c10785f11a5a2c142a98b08828300542f5833500d6104404f808700e6014c0a08605145a187436a840d080e102c1d98c2718262fdc05386250dba18e432a86910f7e28c61e383ae936738b45c246058822027c2f685990c091ab636586ac935f0054777460580d610440a08575013e021c0398053081a102c1d98be318260a3410a80a70c46189c36d86cf0cbe193c302850b0ae2223e2bc88e3054118165f180531c723bb20a0c09f00e600542f68c03180a061c2058eef01422fc45ee8ef7035a30342cc856e80d7027c300806a813b394c57d406b8822027c2f686050b2a0274043801500a601ac5168675111e061c1d98c1f099e132c2bf89a108ae13440a0488f8c0a01ac5168677010e027c20885ed0b2a19d404e807300a6029c31186250db61b7434b8691111e307c5f9857f1b8e1f6420c8b671829223e302806b145a19dc0398053014e189436e86550c72188c36d86970c22021c04f84110bda165433a809d002a223c182869a911f30042bf8b09083a17c426884cb17f901ae208809f0bda18142ca809d070e021c03980530b5e169c0fc852700d6029c0c38c1f1342300a035c3870b4e16bc29384110bda165400a86230c4e1b6c36786110d0e223c22b84cf11e201ac4d0c57f074901ae029806b17dd23c61c385a70b5e149c6018bdd181e302c43ac5f10a262bfa302c09d0822027c30e406b842a01aa0b4c0870bd6267a0a2c07300a6027c0b780a70c4a1b7431c86230db61844120808716c2181204ec411013e021c2f6809d145a051430085950cea05a40c383b3183e2fcc202857f1023305429d8b0082d3021c04f809d145a051430084110bda165433a867700e6014c05386230c4a189c36d86dd0d9e184434b86390caa1a1c0b4869b060a307c2bf841d094e106234dc08700e6014c2f58153138a00040048069052e093233ac5eb16c2303c4e189c909ab15544e24169882217b42ca8bf317e230042bf8b09160217c42b08bfd1c3e10145fc4145802a17ac2068169002a17ac19a81448657302c22d8b82828b101c206809d015e02dc059809f010e01cc029832b02de029c3118625028a1b6c36e850b0c221a5c31c8571134215e420e8419078613546198c1b07920c145ac815102c6024a26ac6270d9e1a1c0438053102230541a9867507110cae203840d013a28b404f808700e6014c5f98bfd17e20a0c43a409d870e104404f80870b5e169c2f6809d0b2a149c1958187183e0e942bf8ebd18050e965848b010ac22bf2195c09f0c02027c04e83a5065609040398053014e0e1c2d385af0a4e10442f68595010e23c44d7869b17d62f7c5f78405060a135473789b0935f0e1c2d385af0a4e17ac5ee8b61181e144c4e048f18482027c1d280870c5a1a6c5ef89d317dd1a6e0398053014e189436e86390c461b6c3088087027a085400180690a26000460f8e5b02a518b660189d3181d0e960fc89af1bed0cae2f6809f016617ac09e8411013a18b412b825b036209f412e802d070e01cc02980a70c461b6c308869706561a6c20783a51c7e2fba34dc3bf07860f4c20c857f1d8918b61c385a70b5e149c2f685950d363002195cbdd1cfe303c0d48f02813b00542f5840d013a05a619a83b2813b00542f58335081a02cc04380730bd605a460d809d0c5905a620380b3013e01cc02985eb065605a412d81b111e22f7c6018bcd0502085401b8dfc91e3027c043807300a63bdc43ac0a70c46051447886db0a161a5c2b88579083a19d625b8a648657101c05780b3013e01cc029816f014e188c0a286db0a161a5c2b88579083a106440883c317be305460183c9078a08546e68b4f1c1230420b4c407013e021c039801500a62fc45f98283014e189447886dd08ae116c31c832b1701027e04380150526027c02f8a2d02d20f94124887516a219d44d98c1f07e618ec06e80bb0fc215943eb49b38eaa021c00a85eb185a0c142b38763168d21d612483e5070e0fbc31d8b8711560fe231dc63b186109261f283e907da0f9c6df80a10c76309a0b4c015179e00542f5833502d2092404f8a2d00be) (ReplayFast.packedGroup 6 0x3bba018c0991811003604f86070062001404f808700e6005402982a9013a28b436a80a70c4a1b7431c86550d2205040a2835101c6305c60f8c13080630543ef853b17860ec4005800d0786053c127816304ba09845a780d7012d038e47f86d5055201cc2f5830513861d8c0a981510442002407180e502c6093412e826104be0f4414f864113a614ec6168e55184d0d460a28141000a0aa403980530062027c04e8a2d0daa029c31286dd0d22188c36d861b010e0d4460b8c1f1b8e305403f8d6b07f63b3c5a74351828a050400282a900e6014c018809f013a28b436a80a70c4e1b3c34386250dba1a4432a8639010e00542f58305138627243b1815302a2002c00480e302c6093412e826104be08841a8829f13a615842af838f08ae133a14fcb7716ba2f64026829e86a317ac04383050ec6272403980af07fe0fec2af8bd70be202445bb804d17b108862f589c9138617b42ca84d5187905160a082a900e6014c018809f013a28b436a80a70c461b6c32f808718022fcc36a8345067208ac50b8a1d0aaa0a820a0c005055201cc0298031013e027451686d5014e189436e86550c7205040a28c17080215dc050850b1826146c60e414580be001404f808700e600542f583050ec6054c0a8800901c6058c126825d04c2097c0a284011c8a15dc05d872b0a16035c5ad80a11c562d4a0a2cb7316ae2f4c30e804d015e02420a0ca2d17f610042bb80a10a162fdc28d8bfe813b00141548031010e01cc029814503f2029c31186250c4e1b6c36e86cf0c2218e432a86910c9e02740a08221182e304c5ef8c1f0806085460a8e391786142c1a884c989923042110c087000a090447f81f9055201cc2f583051386054c004824d04c20f4411086059cf62fba110c2a900e6021c18281530002014c10a806482830274002809f002a050460b89d5145e2fca0a0c09d000a027c00a814117c62f6c5f383fd145d0506154814503f2050404e81450062027c0438c011d0a0e7c7788c2d0be20d2475c8bb2828301f401885eb0281027600282a900e6014c0a281f9014e189c367864f0c4a1b7432a86390c461b6c3088031013e021c1c3809d044218141828bdf183e08542898e388c0b169c2d78527013e021c03985eb138627243b1815302a2270400480e302c615841268b771d8a0974130804f16ba0a7e06b80908443169c0a285af070e149c0fc82a90062021c03980530bd608845ef8bf3183e085403e851315f634b457f81a70aaa096412e8dcc84430514154807300a607e40538031053e08845ed429f810e027c0028145013a169c2d783870a4e005414f8a2f0bd63a4c600429f810e027c0028145013a169c2d783870a4e0aa4039805303f2029c31286dd0d2200c42f580b307fe0fec14f81418282095a14fcc010abe144c741409d8b4e16bc1c385270bda2f9c2ca8c3d0a26027457e4145855200c404f807300a60514302816f014e188c36d86110d360a7c6098bdf042a06b460684c91d56304214fc07300a6029c31286dd0caa18e4002829f0062027c04385eb060a27243b1815302a200240b1824d04ba098412f86151023014c05386230db6197c10a8c0d06463ad234dc005055201cc029809f0c0a05bc05386230db6197c0a2829f0062021c5f38c17042a06b4606888f0add181600282a9028a0a7c04f80150c0a18b67778bf28c0b00141548145053e00c404f808700e6014c14180a70c461b6c32f89af17b608544478005053e15d2154c18702fa2eda0a2c1450552027c0b78031010e01cc02985eb014e189436e86390caa18145ef83050ec6054c0a8800902c6093412e826104be18565a48e5d178d181631386cf0c9e188c36d865f0802014c10a8e390a1614442b785790542238c60e42a9813e001404385eb182e0c141a288e3131d05161c3814508023a620a2c031000a17ac5f38bfb182e0a3403e8257030e050612e8bce806300c4035c09f0c0d00c6002809f1812021c03980531806061c0358c0f0522029c31286dd0c7219543488031180a38940a08a2d0c2a2fc20a0c3fd010e00545ee8b67181618b404cca2f17e100c604f8c03030e01cc029806b181e0a4405386270d9e1a1c00280870062303c60488f107fe276a035c09f1806061c0358031945a00c2035c005013e30242008c03030e021c039801500a63bdc05386250dba18e432a869100d638947778bf116c23922035c09f1806061c0028c09070e23d4018c14517e1001604f8411000a0f941f483ed07ce18746df4005813e1804208809f0bda05042ca806b010e01cc00a80530bd60aa46118005145a19dc4088187014e189c3678633006215fc33a89c5185a0c1448084ce806305040028a2d0cee01cc029808700d6104404f85ed0b2a0aa44088187014e189436e86550c72188c36d8611027a1a6a002cc230552104404f85ed028216540358087002a18140028187030a26cc1d94005828207e41548411013e17b42ca806b010e01cc02985eb000a307c5ef88110afe268410a807d0a163734696825d1d5900160a081f900e6014c05386270d9e18cc31186db0cbe0aa4208809f0bda165403580870bd600142bf86751612271418f82a1042a37245f5400596a201f40a081f900e6014c05386230db6184403582a91b7e2fbc10a806900e6014c05386250dba1a4431c80870062)) (q (ReplayFast.packedGroup 6 0x306c609835306a1027e1428005002a17ac11483ad0452027c1428005074609241478575000a005402f80a111ee35f45d182b3055a0572147c2290aea027c00a8e9900c235f40a042498aea0a14006838707d23a641478248874717b403d807900fe2d0c1ef8e0f174909260028087145a017c2bc800d002a014c47b8d7d05660ab40ae8ba90d1a2e52114c09f050a00142d385eb0b62103420583a304522e9c33c8dd104922e321d1c005081a021c20583e5016e02cc142800d00a6063c5d18075051237440538b890c461b6c30884d505da2f8a114c005081a102c203809f0b4e17ac2d88229174a30cc6e88b8b049311b422d8ae3064a26e2114c249145a0014206808707ca02dc0598285001a005402985eb045237440b0802901be081c2858e1f00621a2414486bb17fa2e0431a8bf4845301dc1248a2d000a103404383e5015e02cc142800d0526014c5cd828900d600c405383c3078a0f24285862317422d0c2b886db0096025430882a705562eac2f38483045201a2124c005080e0924002840d010e0f9405980150bd60e8c6e881610052096c1d8828907a30a345ed43b186a601dc142800d00a600c405386270d9e1a1c32c838887470014206808707ca0a140068b99051a00c4110c5111755027e142800d000a00542f5809f173e01ec48e8161003a03a40b480050c9a2e7c75182d900a60f94203840d0816305460d83a31825027e142800d000a00542f58221013e0eb65d3832980f624740b0801d01d205a61e880ba813f0a140068221000a00542f5809f02d202845d1807b123a058447b80e907a105a6142800d044215dc28581690512090400282d900a617b42f58e9908060eb403d807917322e945d583df07ce0ea410e875d0f720ca46f343ad850a00341108e990806018404f85750aee142c0b4828900ea001400a80531d9a021c1f580a70c461b6c34b83ad1dce2f921d6c579050a003400282d90752106204fc285001a08842ba85790aee142c0b4828900ea001402983e9051e021c053809f0c46189c36d86cf0d2e1a1c6b18419175230cc1e1807b07790886002840d010e102c20383e5016e02cc0b4828900ea0a1400a80530bd6029c31186270db61b3c3088633044213541d88ba70cf237440b083ad17191356002801500a617ac5d18161005203a45b784c9806a10a66f980648763001400a80530bd6027c5d28c331ba205845c583ad81be2fd2110c16900ea0a24002840d010e0f9402980a70c4a1b742ff840b080e02cc14283ad049e2f9c1108c30875b01d400282d9002a014c2f58ba317c6309c0b081ad075a037c074800f006a2dba127c005081a021c20383e5013e09265d28be51ba23c120b4c285000a00542f5824f02d228b45fd8b9b049201ec48e816101d20ec447b83d181aa05e21d8c005173637445c085eb00f600540b080e916d200d416c8053080e103420580bd17fa063c1d1c3ad06a3116c03382a987120a7e6f48610850b100445540a5800a00542f58b9f17e601ec0524169849e001400a81691d3215dc2ba8061070e142c76b8e8517f62e6c5ed807707ce01ec1468b47010e3b9a0b4c24f000a02cc203840d081605a40c780bd010e0a34110424f817e032c41a422180ee0f940028053014e189c3678687013e2e9c33c82851ba238d45c6418f800a00542f58ba3014a2fda0b4c005002a17ac5cc80a517b502f600280150bd62e945fc80a59c5e058204fc00505b20ea403540878316063c5c78dd1175101ae03b80530062029c28586230ae21b6c2bc8dca8063014c03b860d1c3d001675e80050192031c5da809f002a021c00280c9017e032c018806b0b5e169c052805f170e02f460f8a15182a0ff44ea853b183a14742868afa817b027c1828168814b027c00a8087000a032405f80cb006201ac05e80a5169e307c03c8d6b182a14ec3ea8e5701c72f7c60f85af0b4e149c609851315f5029600a8005017a17ac043809f060a1d8c3b080cb0062032405f806b017617ac4e489c30b5e169c1fe8527138215841718bee813f001406480c7176a001405f80c7106d02762d785a7070e144c29387cf15fe17c4718406b8bd6302460b8c3d106a0c144e989c3187214ec61884050c7500c600a806b080222ac00280cb019200c460183050bd6021c05e8e0500f21d8405d406b800a003606580c7177d0016035800d013e021c2f5809d014a038c0028305138627242b28349178a0cf44c74005801a02940028dd7183e100c1fb8566814b027400683e5002a093c052805f014239141108c1307de3052110c3e50aea005472280870bd60c1439589c30ec60e8c05d8429135902961278221013a003405180a507ca0054029829f0552236c5ef8c1b18260854267846508ae2e1407286950c6218d436d86bb0c2219440328e390072142c26442a9810e027c0a2429f849e088404e800d010e04f41f7829f182a2edc6b58175169e059c427429f801a0fd41f78005013e021c182829f0ede249214fc2410bda17ac6198d6b04f22d6413088f2849f027c00683e50c39088604f8c03010e05161a4814191c622a204ec00d000a027c043809d01c605141fb83f30ace0d247718403028230520a2cc1f06922f140a0c33d1151038e7138c0e813b003404f801501322fcc04e8e85073e0fc46fd8bfc813b3bf477c409987ca) (q (ReplayFast.packedGroup 6 0x2845d1807b123a058405d80e9041d0876018800d006e00542f5824f00f624740b0801d01d2005410e424f9dee001400a8ba517462e6412784cf08ca0a0e1768b78849f001400a8eef173606b416c8077173a085406480530bd6021c5d48be1181a20442b785791b9a091c24889c88063003401b80150bd600c403d891d02c20074074821d8c3a02ec107c0d702f102f60c5818116f501ae06380c9176900c60068037000a2e745d2828300ee15dc2858bab1c5606045ca400d806e001400a80530bd602cc05b83e508021034205800d010e00c40b0802901d2096c0b7806b180a309c5b78077006a029c31186db0c2237540328df317c501ae01b85eb0166005401881610052096c0b780e9000a10340438401016e01ac103850b017905be0b786d517e102f605e8c3b17f630c460480751c55027e006805309a62da2035c5eb0166005401b803102c200a412d80e91ba200142068087080200341f280531dee3bcc03a80a70c461b6c308806b001a2f9c5b98dd5181101ae01b8ef70802003412781448063001420680870802003420583e5015e02cc0298b9d174a2e9c5d1828300ee01ac01883c3078a0f242858ba11686012c04a825d06723a2201bc00505b2005402985eb013e00dc5cf864d183e01ec0b08ea30056083c03a828b0a7630541e083e507f610140068c1b031a2392107c0a5006f027c00a85ed006e083c5168329051e063c208807f077a0f0476a88f6841f00dc00280150bd60874107807f08060f045d1802b02c1083e10e809f03f200dc00a8329000a0b6400a80530bd62e8c5d68b99174a063c030807707e601f41348d9104ae3b5c5a38b97168602ec0438ba90352083c05f82a50be234b42a988e8843b027c0fc8037000a005402985eb082e133c22b8483073e01fc1de83c1078600b4015834d06ae36845d08bad173239a401c83f7071e1a0c342868b0db61b74351867f0bfe194c1b6836b04b6001416c84e700a6380c5cd81ad1c72003c10e820f05de0bac21c8e60890700dc00a8417099e115c2658387013e07e42d385b10906374474e4483870e0fe40028053175a2e645d2818f0a260d4c134838f172e1a2c0d4820f0d46194c0fe44178b4e027c2d783870a4e07e401b8005002a014c0438417073e01fc1e0802b069a36845d68ba91cd20fdc2f8838b0fee1a1c3678627014e02fc0068d6b1685105e04f8037002a105c19485a70b5e0e1c2938005002a2e9c5d68b991752063c06e85f10a2601f43fa80ba882f027c002808703f200dc00a832901960e1c1fc8005175a2e645d2851300610ca62f58328831f00145f64037800a0b6400a8037031e28b420b88e1077214ec26a8c2707fa30c220bc0b7013e28b414785eb016600540b08029040e16bc2d383870a390a3e00282d9002a2e9c5d68b871d3d063e0028037082e02cc04f80150bd6063c2418dd102c200a412d828f09ab100c5c38c2889072e9c1fe8ba2882f02cc00282d9002a17ac1ff8f0d080a2e9c61881610a7600a412d8bfa831f169c04f85af070e149c01b8005002a16c40c78b87187a2e9c5f38c390a2637442f88b8d08da116c574418f800a021c04f81f9016600542f5818f1ba208a60b0802904b60a3a0c7c3e50166001416c85eb175a2e645d28e9f00ee09a46c8825b172e2d0c0d380bf1e0500de05b80b3013e001400a85af0b4e17ac114818f010e105c5168245006e058401480e9040e120c201851c8907142c5168245000a021c06583e505b2014c2418075014e188c31586db0d46184435e84d50a761e3461a85f10af615aa26ac0cb00a62ddc269c03500cd120e2f684110b2230045fe8bff0be215ec5454417800a08a40c78087013e07e420b418f816e02cc00282d9002a3a345a38405031e14ec6134417816600542f580371ba20584014825b051e100c5f183eb85da2e22147c00505b23bcc147853b052100de06583e50166001416c80530bd62e8c5d684031d3e2e941348d9104ae01dc5cb8b4304ba029c01b83c91c9e022205ec0cb07ca02cc0298031017a0ec65b882ad80ea00d447242298b4e027c1148169016e17ac059801502c200a42d783870a3a081a0b4c5eb016600540b0802904b6374400282d902d2101415683ad83162e4c5c583518a762e02156c245000a0b6415682490c0a144c77a42ad81960f9401882919e0a2f920b4cdd10b4e0e1c2d785270bd602cc00a81610052096c122802b019610441f2800505b2014c2d88087081e11b41df83c3052205a432d8075014e188c36d86970832105c26c82ad0aa62f12156caff096e2b72148cbeb05da2e3a0b4c2450196001416c805302d2092403a80a70c46189c36d86cf0d2e1a1c772828f9e362e4a124cc010a262f6a0b4c2450196014c779807502d108a606583e5000a0b640298bad052208a45168e031d3e10140438ba9014e17c431186270c521b6c36786bb0d2e1a1c3508ee509a508a60028bad05220e1c06583e505b216bc2d385271732144c1248e9f080a2ea41148a268493001402982691b222e5c5a1820f0bf908a60028bad1732144c1c385a70b5e149c14880cb08220f940298087081e2ea42f887f702d3029c31186270db61b3c34b868715c9027e00280150bd60a14006809f173e01ec48e8161003a03a40b480050c9a2e7c751805307ca101c206840b182a) (ReplayFast.packedGroup 6 0x14ec60f409f8bd60c144e989c117de1444621409b800616bc2d385eb16522cbc5998b3d060a14ec4e18d571caa149c76d8b30800f0a1402e800d000617b404d80fd174a2c8c5d38b9501b2033c0038e990176395403c83a309c22ea41ef83a909b21eba04dc285006e0034701809b1d3215dc72a850b013e2fac6198bc1187230fc02b81ad07ce028e10d80cf1a59027e1428e5509c20e1c02e80030bd6027c6ab82e9093603641828c31177a1d9c05d409f850a3954270805d0006027c1828b2f182e2edc06c84d90f9602ea04fc28500ba000c2f58763137e198c05d846301b22cdc26b8b3481370a1401b800d081a102c003806b013a026c5e080cf0cf1027661880cf1779026e182806909c2169c2d8849b0cc601d6097846680d7305c0678bb680d3000c59280cf166900de5fc803718020fcc5ed805700062cac06c8b9b00ba00347018bb300d201ac05380c1169601e405d406b98020fcc5ed80570c4e1b3c343806b1caa133c5fb845706a609241c7406b8c521aec35086250dba18e45d98c0107e6000c59580d917b62fcc5fe85f1093612f46ff84d9029e02740058e0680d32ecc5fc8c0107e62f6c02b800d0b5e169c03480a7019e2fec1dc83ff07fa09245fe85271d0501a660083f317b6015c31386cf0d0e01a46ad835304920e2a034c6290d761a8431286dd0c720fcc5f985f109360e9c25f4037850a2fec0018b2b01b22e6c5fc805d001a2ecc06780071d8602ec2708bfd093617ea006c00d05120a1c5ef400d87a22fca003c40b1c7a10341f282851c06029c0038347001a00d67548b9e801b0f942058e3d014e189c367864f081a0034104801517be304c5b28e38802b0504726849b05c62faa006c3e5081638f405386250dba195431c86230db61a5c20680af050a0af415b857904ba00341828c17176e38ec60d400d849a00240d6815317ca126c5f540078c521aec35086250dba18e41f28bf317f22e6c5fd8bfd1766126c26c83a7097500162068e9880073af4002801500a617ac01b8003173e300c326807b1ba2058403580290056037c0038c1508060f041df8c1307ca101c1fd84050786029412d8677183e306c03a818d013e029a003c005000619345cf85eb00f600540b0801d005200dc0358ea305b201dc0038bdf145a2fcc0b7853b183e00c40068053049e029a018c3e507de02846094007800a000c3268007001b05fc5db4007806e000c60180050c9a2e7c2f5807b002a05840748b6d00d6375430886db0c62188c140807701be014c053812107ca0fc422b84cf1835000e01b8005002a00340018a2d02de001c0188181017a37445ca4031880601fc1cf8005002a014c2d385ed0bd616c40188dbf1c4a2e8c74280c91ba2058403a802b07820efc1f283fb080a0f0c0538c290b2a1e3423686230afe19d42f886db15d61a5c259841a8063100c03f801500a6169c2f585b100d200c448e816100d600ac06f80e907820efc1f283fb080a0f0c23680350136027c053807517020c845fe409f80a6188c31386db0d9e1a5c319809f171a2fd461c409f8afe106204dc05318020ab45bb403582c6001416c8c0b17060cac5b58bf1181e17c42ac803500ea091c46c8919011e2d32018c005002a014c5ce8b791c062eb406483f7014e188c313862b0db61b3c35186970d0e1af40188d5f069a0e2422b845b099e2ea2034c00500a637445ce8e03175a03241fb80a70c46189c31586db0d9e1a8c30886970d0e1af40188d5f06ae1a72018c005175a0fdc5ce80c90bda0fec2028ba70b2a2ea42b48674800f017c2038b630c39000e0068403006e001400a80530006026c0518087080a133c6af80bd08ae0d341ab8dd117422e745d18b9900720854154806880070034201800500062e8c5f18dd107d5000e01b800d1dee00c403f80150bd6000c6e8816100560f040b483fb171a0bb45f340039dee00c41cf800500a62eb45ce8b991cd20fdc06482150006182c00381fc8063100c002801500a6101c4c38d5f00560d5c6d08ba1173a2e8c5cc8b9b0072032410a80690c221b6c32582211c71003600282d9001a00c4516818f1ba20eb40068031145a063c2f5807b002a05840748029006e01ac6e88245013e014c031821d184e2dc45fc803500ea0a3c05383e50eaa08bc619428f80be093e02986230db61844214421d801a00c4516818f0bd601ec00a816101d200a401b806b1ba2001416c820f048a014c0318077043a029c1f283f907e20fcc620822f899e117c09a421d800a0b64516805f00a6188c36d8611043a14ec2648b68843b188c36d861100a62ddc01a8065045e310a04fc00d006e001416c8031145a063c6e8806b041e0eb40c785eb00f600540b080e9048a0e1c1fc8053043a027c1d88bf8813f17ac03d801502c2037c6e88245000a0b6402980770452029c31386cf0c66027c34784ce813f09140298077014e188c36d863f0c22001416c85eb00f600540b080e9123a058c1ff809f0a762f1419e81a0843b063c2f5807b002a058406f8dd1070e0fe400282d900a6087403b80a70c4e1b3c3198229049e14ec3308120849f014c5fa8bfc84530d445c9421d80a62fe45c58c3300ea116c700420f980e2fc429d8c0e80630034018807b1ba217ac00a822880630014754400d806e001400a85eb001a00c410e805f0c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d4006840d0996133c2718461011100362f682790bd6138400683050136126c41889ad137e263c4798083033e2d12006c4e117e22d2c5d98bfd17f60f2419e84d913f1001e0018b2916560c140018087081a132c26784e305da118459040058bd6001405880ad017205ec0038b9f174a2e6403b8057051a00345f68bad04d2364412b825b07e62e5c5a1825d002e00ec00a814901822e5200ac00316460f0c1e48ba71aa60a9c217400d97320a3402b8ba500ee05ec05c80b10bd60a142bb8bab174e142c1f3800d04d2364412d8b971686069c10881fc801b2e941428ba707ce02e42bb850b17562e640bd800d019e2e52006c28d00ae086c6f34007800a05ec05880030b5e169c2f58073002a001c5978bdf00ae24b400681f9183e375c0c28bf304a209a412d8bcd005a147c60e8d4f0a1e084460b81fd818a34b20c2c007001a307c0028bdf182a005429d81851d61062e60b8c150bda2d3c1ef81750792059c4314185983e2f7c1c385af0b4e0664174851f183a143c57d400d800e000c5978005017202b405a80b10bd615d4006825704b60a9c0bbc01700d900360038c15050a305c1f38005017215dc2858c1d17be24b402b807302f60034035821b1a5905a66d68c10800f001c726414f8bda164461e8b5d18860f2455340e38a763a9a052c49b13a6029205ec4e3098902262f685eb07be05d47798305017a0bb45f38bb101122d2205ec5eb16f62e340448b40813717ac5ac8bc1187202260b383c9105d021e27080030bd6355c59c8b35164a00de26c89be802b001400a8c15006e026a03ac2e717bd00de5ef80b91d32307c60985130b4e16bc293811f073a2edc24d80e30a762fcc1288d9102ce05d44374015800a001c5f28f0501723a6461b8e6f0b4e16bc2938199186617c47398aff060a051c5fc88811b2205d2003c347092e0502002c035000a17ac003807d04b6007c00185ed002a2cbc60f80d9017601d41c38b47006e38a417489d50b2230742bd83a480eb001c120801504a209a45e6803b17be015c0028dd7182a01cc0fc85eb00fa096c0d38c1306a601d45c280e5030a003c2ff86dd0c4a029c0608bb680eb2f7c0028c1f1826144c2d385af0a4e000c59780070482094460a85eb00fa096c00f8d910bda01d40c783df182e04ac1e48177167e218201bc0dd1cad0056003807d0bd6096c00f8037168e0d1c00a4037830e01cc00285eb000e01f412d801f02d200dc0c782911b2201f42f5825704ba096c2d385af0a4e38f40d38241010e02f42f683df05da2e345a08b890792269c28983251561021e0398b93187a20b45af8c2f01ca022201bc073030e05a414885eb000e01f412d801f04d2364412b825d000a01cc0c3808701b205a400b803703f9021e1fc8e3d00062ccc0a7818f010d05a600283f91c7a17ac003807d04b600a400f825704ba364413482410bda062c0c783df02d2036405d8129025604bc2608177167e0b8c6d78be917ce2ec426d885d079239320c7c0dd07fe02ea0c5c0050bd6001c03e825b00ea021e2d385af0a4e000c5948b3d1662355c43a8b38800b17ac003807d04b6000c043840d081600145cf8b23173201d41414005800e021c205840d0bda364414283df0bd601f412d82410006169c2d88005165e305460b82511836304c03a83c909362e14236845b1521021e2f5807d04b6007c76b8574800b01cc0438285000e01f42f5825704ba096c6c88269048238f40028efb02d201d414880051d3202bc71e80731b220a142f5807d04b6069c00f801704ae0974134818b01ca063c24d81fd9bb205020c7cc3918562f545ac808986a600ec1e480c50112003c301861e831717b41ef85eb137a2e345a083c9135a0c9454c41698006053c59940758052007c2d385b100ea04a20a7c00316522cd45938b1f051a00ec1e480c50293363404440078b5e169c2f58007010e2fb40c38185076630545ef8bf3183e2e1472a853b0a4e304c07185130292273a043c169173e062c043814f16f105a60c3818507662e140a7ce550009001e00380c90135037e0018b2f070e0184174806d008200fc7238b3f10e1032617180bd85ca2dfa04fc00316520bb4590409b9d622f7a01bc49b137a0bb45f54007806e001c5f6809f017a39541c3809b01b201740648c1505d2239c60f40c99caa0e1c5f680c901be3abc3c640df860a17ac40a40c9860a39541c380d900ba17ac1028763017502960528c40817b169c2d78527013603642f580bd182a2f7c6098c1f0c32144c29d80c8817b169c2d7852700ba17ac18280bd17ca309c61b8e730a2626c43b58d7d0646264a05ec3050b4e16bc29385eb017a14ec4e78e6b1cd902f62d385af0a4e17ac5f78c2f188614444d140a589c2029461e409f813e393460a409f8b4e001c2d78e03006e026c04f8e550a4e0ffc258800d0bd602f45ef8c13183e144c29d80e30193273c0a38d8110fd02f671e83e5015e047c2f58305017a125c4e1853b178a033c05386250dba18e432a8816817b0e84731409f813e0e1c1fe80bd182a30cc61b83050be2272a05ec4e1017a306c24b8c2c817b126c47f80a5176e307c26c853b15e502962f5830513a626fc26c8bc4813f103c208809f182a30cc61b83050be239ca04fc09f18363104182853b1dd1027e2d385af0a4e126c47f809f01c6) (ReplayFast.packedGroup 6 0xf140b44069800a002420685770a1615d42bc8087050a28b4701818700d22fe4618809d184e0a2402c83e9014e188c31386db0d9e1a5c343841d1da20e32034c187000a002420685770a16021c1428a2d1c0601a401a40df87de0f9c614406981b208dc02f8177040100d60018b2b00d22cd4598828907ce01641a98e42801300145168e0300be000c1d98009165e30545f98bb7183608dc06c83f1093600d460f86770a761f4c06f8c131b8e1a4436e8625014e03046a38b4e806b306c1f88003165e2edc5168285010e305c0358c130296136402c80a70c521aec35084bb08b611645c2812f183100260028a2d0bd600245de8c3317f20c1401a8c370be20d1c19d899a806b000c5998c33177a169c2f585b1050a021c2708c31139613644df84b91376119c097846c801300145168009068e00d45e08bfd060a0cec0fc4035893600d418289d303f20cec5e2403598022ecc2f8833b143900261d98005145a380c2cf85a70bd60a1401a80d9010e02840908145046e0d1c15b82bd04ba15e42f281490012033c5d98bc1060a126c4e3898f0606229a0a4c5eb177e30e45fd849b060a0cec4c74009814e189c36786870c4a1b7432a86390c461b6c34b859f0b4e17942f5800917822ff461f8c2b060a1efc19d8999071614c445140098936002471d8bb280130c14442800902a50516144832717fa2fec24d814a82430f941f78b74814313842f5805917ee30ac6148bbb060a13643b240878816028201bc5eb17922f545d78305093600da01ac00316560c140434005800a00d2003c50b1bcd00160038bdf000a300c1408057182a01cc5db817d019a048460f8dd7014e188c36d863f0cbe052419f8213054215e42bf8c17028a35620a4cc151836126c60f8c030b5e169c2f685930a3e30742be83a48243300c5db80cd02fa0d245ef828100ae01cc19f82130346306c20681490342029c1f78c13024206b4496862c8243000c5978c1701b61034066828100ae35d410285790241068620680cd0502188c36d865f177105266018bb7019a052431186db0cbe068415041a380e617ac1f8849b1b9e1df44c78a1704ba091c6ae4121819a05f40018b2f0996133c72a84d108ae2e1407281210c621b6c31f865f03460a740b1816704ba392c5a74205881a15d20d0c40d0af215d2071c5eb060a038a04fc5eb17f62d5c1828261067223ba00ac55315fd001e00380051dee0d2400a809f17ca301c5de8057067a03340d08c3303323c120fec5eb041e2d8475341f98bd6263c4ca849b034f14ec6204015800a0d240038ef7030e01cc001809f16662f946038c37177a015c19e80cd03f2068461980150102069c26581450c8a1aec3148665014e3a1c2ab82091d95069e1f281a683432ef461b818700e617ac3aa85f1014e28744cd8623028e1b6c31f81a083f3301c5de833d00062ccc02d8c37069217b42f58bf902a20c1403c80d3132a266c0c280bb0aaa0ffc2ca8996834f015c03e85eb07fe095c12e826d1c1a373c1058bd2828b13440d2409f800a125c0a2409982ce125c41f401580fa17b42f58def04ad001e00385eb00fa096c0d881a704ae09740028ef7030e01cc00a8be5180e2f445de805704160cf40668dcf1aea026200ac005000e01f42f5825b0362069c00f8017002a02b405c85770aea027c0cc81f903fa08ec03641fd80062ca45928a291d02015c19e8d74813f00b400f85af0b4e17b40ce85990a46049c2d140158bda01f42f5825704b606c413e801f04ba3bdc0c380730006026400a840d0176034c04f8b2c802b0d2477b818700e6003404f80d30176100427082e317ce2ec400a8bea813f000c5948b2514523a0402b833d1b9d003600185eb165a2ed460580d3093602ec20084e11812136450989bf063e2bda003c005000e00345f28bf9035a015c6038bbd067a03346ba82171869003600380b90aea15e42bb850b015a02d40028ef7030e01cc2f58349001a06640a081fd040a0c1404f803f00da08240fc82111762399c5bf833d1d9601544ca86670756376a108c305030e01cc02b81ad1c72194c32786a30d9e18ac32b82530756029c06689a4840b066477941fd800a0d2400380b90aee00340cc81410a163bdc0c380730bda17ac13c8ef3060a07e40fe8bb11b822d220fec05703fa38e410b82ed172107f60d680570ca6193c35186cf0c56195c129824d0756098474580a683f337e45ee400d800a0b8c0064007800e39320c2c5eb131e266c61984b9096a263445a899082a32fe460385ed0bd63712003c0070802001477b818700e617ac1a482e317b62f745d88305067a03343a98995131e0eac24d80a717d6188c26586db09a238ca04dc5ed0bd609e40ba809b060a05440c2849b178237045ac41858bd6263c479833d04c22d120a8c5eb176a2d346058167093620c204dcbf116962ecc5fe8167067a126c41f400d801a2faa003c00717b60c140028bdd0bd60d245d8833d131e126c0a88bea801b126c0a24007800a001c77b8349001a026c0a8c40d029b132c1db84ce8137034c02b818700e6022418281ad030a189436e86390caa093412e8e4b0136058c0a8814d01ca26f20c2c14918122efc61c80cd1d6d05261f380a701a238da04dc0d31cb102262708bf117662ff45fd8015867a126c26c8a12801b00141a485ed07be)) (q (ReplayFast.packedGroup 6 0x27404c813108d100d601a8bb2813b2f040b38b588133198c1238923123612dc4894089800a17ac19a819b032e26f424d82e717d5021e0018b2105ce2ca203ac49b07522fac5ea820d101501a60348075028e221c763888280eb17ac4e84069960a0e9402bc55b15f5015628f81f5002b0e942aa8014806b2f6c5a58167101e086c5ff403180062c9407e8175163e059c4384005800a37440188ec9171500c603b8005027a0b6401a808900d2082402b864d176e300c02a817f1d662f7c516823502de2fcc5e6853b04be307c0188e1680af01a41048005006a022409e82d9068a05041d58057145a08d40b782e500ee37445bd8b83010e0cf403a4069800a0224002806900b60264056806c813717b46a983de81330014034805b00f617ac48e816101d236940bc40899ba2000c59782e51641021e6e88b7b17062df40c080cd067a373c12e825f0c5e2e0203aca2d00b21e0c5c48087045100d6002813d000601d40448209048608dc01a8b2e811301d402f80050006022459780d900d201b2044c075145a017c002813d0bda0d1c0ae82d91b6a080413d8035002e0354036403580ea28b4002800316662cac01a853b167902060d38bfc806b000c592818100ee28b402f807b0bd6021c14280350a1615dc10380b90052058203ac00500ae04f403a864c80d7016c0364069808201ec2f588dc80af00146e880c8806f010c6b0400980aa015c5bf4005800a28b40048ba517da021c5d183ef006e2e740438ba300b22e7c5168b9b0512000c5918e03172a0604066833d00d2082411a8ea51b9d01a65cf8b95173a0cf41a4805f1b6a2e745168b9b0bda2e5c13b825f1112088c5d5403780122e940028a2d17da021c5d1835307de2e7c5cd82891c060a145d38b9500b2060406780a70c46189c36d86cf0d2e1a1c1c5850b0ae215dc2bc840d1c762ea2006c10b122d00260028a2d1c06017c00185ed001200345978c1518062fcc01b8c1f0a7601a406d806b00da0104021803f1c8e09dc1328b3f103501ae60f8a2d17e6300c0018b2f0bda08d42c98c1d179a09dc2be825f124d01a60068c15000a28b45f98e03001200dc60f853b176e300c1a485ed0b2a305c2bf833f145500de6018bb7019a05f4516816f010e00c4609805906a6029c31386cf0d0e00dc2008ebf0aed00de0188bb702fa300c0668a2d02de021c6098059014e189436e869106a6305c30e840d1836126c518400d80120d240028a2d000617b42f5800d1666301c5de8bf902a20cf4182899b132a061401b8c370aaa164c4cb4037807e28b402f85ed010e103430e85750136354411a8276801b00241a48005145a017c2f685eb00d2003401b80db00d60c14040806d046a09dc0fe80e3178a2f6412f8562810b06bc0f7406b81b6061c1a48a2d02de380c02f85ed17e230045d983f3019a0cf4035803f00da082411a859317fe15f43c3862080d72ecc0ba8099169500de006800500120d240348187145a05bc2cf85af0bda00dc03583050102022411a82770a060274050808501a6027a050c3e707e630f204fc5ed00f2025472583dd02e60d540868382810b001451680090692003403583050bda17ac1ef80850ebe1db41d4875a810b17b40028a2d00120d240348089046a09dc104800d00d6061c0b78e03010a07f40718deb013d02762cf85ed04ee169c2f282091c0616bc1fc851d013a02840698e4b02e6169c2d88d81026211ac05e40a18b5e167c2f6850307be053c042853b13b102260028009069201a4516800d00d60c14040803700be01b405680af029901ae2f6859517e230045d98bfb067a15fc24b8a18806f0224052830518162f0419e81f8801b0014004834900d2061c516816f1c06017c2f68087001a100406d85750af200dc0358305010235441048235028209dc04e80a10136021604280df176a030c5a240df819a03045a640a187de0eac78c409d8bd601643a98e151809026e06d85a70b6201e4725809502e6360421281310241021605386230db6186c04d8bb517962d340b3803b04c6021204dc2651b9902062f685eb008200fc7238045167e0f844188833075220ba035cbf117663bec5fb8bff019a016405386230db6197c76582090446386c5e44037880215d42bc80db010e061c1a48a2d02de380c02f809b010201e405d819d0282126c0e08bc11856038419e80cd00b2382c12e8e58801b0014004834900d228b40b78e0300be187405980af0172103404d8089001a00fc2708a2d010e028406f818700be01b410482350282052401b849b01a2097c7098dce80d328b400185eb16562cb45928305067a2622004c00500be000c2d785a7001201a40358b2f046e05140358c15000a28b45f98069183e14ec0018b2f01b208dc5db805f1a8e062a035c0690012001402f80030b5e169c0358b33046e02740a2c14b0a3a080c00b8d52813b01ac0018b33000a01a404e412188d61312035c005001201a4035823700be04840a580d9046e05120a5c3ff01b217b40368013003200fc0228b470b460f84261842c828b017c2d785a70a3a05dc1014121800a01a4035809d8bda164406c8237068e0af2035ca2d000617ac59e8681165501a6004800500be000c142840d010e15d42bb85790a1601a45978c150062305c0358c13046e036402c835307161a0c36d86970832) (ReplayFast.packedGroup 6 0x12d43e4417d874a103a00ac17d002910660128d8302bd103e22b83c5016602c4012807b098e036c2ec815f066a103c1fc8417064a0ee40a3870a882f33341738d04881f103c3e584b70fc1103e25984b90fd90ff60a383f9998a0b9c67043f7891636121f9c47f06190fc625286f887d7077c1f3c5b715510ef62a283bc82db12bc25187aa82cb05941ce830502d90f960ed8274877f01e403e82ab077d0f4604183a919510f2623c82d882db01e403d816d07390ef603f8079084a0f7a0b5c4e709f5059603e83bd02ca059c0b58cbe82cb0ef403c807d1932059465243c1866a00120b6c3c105da32dc661816d19390f161d583a5004602c40948d930e12128c3ee43c180f201ec66b8cb902da327a1dfc54704f106b60d68670877b01e403e807b194233640b68cba87770c74192878e87730c943f0425b87de096a1cec07900f60e6e1cd839c87670bd417d870e87370e6c660816b194d0e761ce8cda8763037c1d7c03706950eae058833507550eb621883de87570d1c1d683a509460eaa1d6c2f90ef90eae17c86f0874f1e2c178874e874b01e403d8174874701e403d81708743128c3b1439d997a05b4651439b82ca059c64d43998a8617ba1cbc1af046605721cac04b01290e3e08780de871b17342fa40a5881602920d8c1b102a508ae1158c8704323402115c22d042608ac63d438b8a6629f21c4c52d0a5629d21c2c6e10da10df627384fc8537161412bc60f0db1081612b8204801309fc14d800910f10db60c880ef02510dae047817886bf0d7c1a54361891617a21afc18f09c50d7627284fa86b3145c0d086a486a3122c26f434d8216038219fc11301c10cf62d680e0867715542fa433989c6137c1a5818f068d0cae27c81f90d6d0ca60df8aa8864f150c2cc432186fa00641c2431981ae025218ac04b07a60c4e1ab837e862316dc0a0430d8bb63612181c2c5062d0bbe0f2817685d70b1407042e98562164a172c1df01bd0b7e0bd85bf05bb16bc2f742db8b6a05ec0a5805106b20dfa16cc43d029d0af61ba8140855b170c2f742a98aaa1502152c4ef005d0a86158834a822f045c071429f89de13b4017429d821a053a148c2ab06950a3e2df85ee851b19b418640c9858a0322144c2ab0b290a1e08c80de850b19cc35b428385460d12140c3ff085602ea139c6ad0a2d09a6025809284cb308473a8d5e84b70d4c103829f00a509662e185bf03e1095e14f806684ab04a4230813a83db07b40f782c701c1094e2ce85ee84a30d841af85ba842308441bf424f87fa0532126c01300d509262c785ee831f066c0c742458336359a121c5450bdd039e0738128845f01441bf4229832e017474a4223808601aa00ac03302ce0052110c5bd0bdd08760c38668842f034c035421581ae0f5c04a421186b60d642dd420f84e617ba0c4c1890e61082e0278d6480cb05fc34a405380a60192033c05300cd081e02c838a840b01641c4420380ee0eba100c6d70d9907f636b86ae83f31b5c35441f58dbe19720e0c67d0cf506b636386b8834f1b1c35841878dc6061a0d1c6e30d65068637186aa833b1a8c324418b8dba191a0c3c6c90b35003e304800e802b031c0298014830b176c6cd418180c2168a04ac079012905ee2df850282ef170c16e416f80be08020b4c07f0775058603f83be82bf017c103415d80be080a0adc07d04b5056603e825482a701f412c41518bd60c4a0a7c5c108a10536030839682530174094409380f2024a048c0790121025e03c8096829716fc28041498b7e14220a2c5bf0a0905062df85068243170422a40fd8b82113a071c5c108a503862e182da81bf170c16f40db8b7a1792067c5eb063103362f58314819317ac18840c380f6056a060c07b02b102f603d815e814f01841cc40a580c20e6a051c0610729001e1cf8006814317646c2409f8b8635ba04ec35d1ad9026e02f8d3e8007000c59e409980062ce2044c0031669021e0018b328103000c598407580062cb2036c003165501a60018b2480af000c590405580062c8a01ac003167500c62a485ee802b275c03240099c321952003c0051d4200142f58335065e02e40038d911bca05d4155857503ea38a4004806901f9002600285eb066a02e419780071bca0aac2ba8e2903ea005400285eb066a02e419780071bca0aac2ba81f50162273400b82a31b2205d4134819b032e000c6ab83a9013638a434c8ebb028e01d2003c0050bd60cd405c832f0b5e169c003800900622c1401a82b10aea2c0428f805703e900d600285eb066a065c01a80868063001c04480fc8013001c07e80050bd60cd40cd81970b4e16c40ba800901122c144388b3f013a04c423484df15bd00260018d570061001e00285eb066a066c0cb80b9065e36f46dd8087000e00fc02a800917da15d4158806c80ab00142f5833501720cbc2d785a700aa00142f58335032e021c0038035807e36f46d84009801205ec05c80770756126c5e08beb17fa020414381ad050a15dc61c8c3f0a16028a003c0050bd60cd40cb8009033605ec05c803517322e545d48b9b17da2d0c1438be1175615dc060821b000d00d600285eb066a02e419785af0b4e022401a8055856215d402a4035800a05d404485eb066a065c043819b01720cbc01a853b1bee0a142ba84e1055602644188247103102662d385b1167e))) (q (q (ReplayFast.packedGroup 6 0x2b02358c64f15991abe2d58d988d5b0d5c0b04467887a119a355c4a1153d1aa62a484308d47129c24e8a3688cf11ec23346a18d42128424e8aa28d432bd42538a968d3b2be424e8b0c8d370bc45114699897212d4573469785e2286a34ac49d095221ca348c959094225c2347c159062d1a364b9849d12f91a2e17c893c8d131a2441284a312e11a2624e84a910451a16342849d094e2a62343c10d01c51a1655284a115ed1a0e34189f90942284a341c49d094e27da340cd4b0bc519fe08684da8cfb20fc24e88408cd7170427ec545086103e633581f905aa03e427e467b86ce038a19cc487067119e625487068cef288c25488468ceb13bc0e7817a8ce7150c2694111822200ba07cc36701f2038a338c67110ce129c43e4671895e12a455143fb87f6101c2cb466d8cda129c254885e8cdb2a6c25788768c4b0bd44b1438d8ac218946f0838c8ccf150c2c84665894228d21b1c54306c60582331c90d093a243a144c54705111986330849d094621aa330cabb095221a232fc4a113e919762508a8e8cb72b1424e8ad08cb30a9c13e4657893e2c0a32ac5430861194e2a282208ca3151c21845ff8a8617fa326c4ad0c99193e24f84a515e5193624f84a510d9192e24f84ab12ad1926252849f15e9191e2558a968c8b127c25289708c83127c25584a5152918fe24f84a515ed18ee24f8b0a8c730ccc06646358b2218ce6c18576854b05240bd837905490d1615883448c630ac42ca462f884a1382316c4250b2118ae15980ba8c5312ac41d46278b5a036a312c4e90ac214f21b1c36306ae052a049c0490125188e4fa84af10791886303896705e2282a303c2f50c0d187e17d88908c3b0c6c1a2461b880e15da30cc2f7113d185e06e83488c2b02bc6af46118b96178a306c533129d182e6af83fb07c5045e1bb81168c130be44f445698ad20bc417a87888c0f0be4499460585f224e2301c2f9126d17fe2f5828e88cf176c23345fd841a145a2fdc5a70bdd171e2e3895e8be3120423344298a5a10a2061c19101de030a2f3c4070ae9168e27585a28bcb1b042c145c7893a25822d1c5d90a39167e2aa856114f9167625a84b71569166e23a8a428aff049423644178972105a073c0e7027115f62aa85330a0914862908a828af715546d5457389ce1b2a2b7c55b071915ae17a8b0e88e311dc2388a588ad31cfc17c874c8acf11dc4a844cd85f2254212ac19904a90d66294835888a7173426640cb8196114a1c5c52b07150f06294835c832b17ac05a8021016e357c1e040f5832a03d210bc03f042d159614983488ac70a4c1a5455f8b6e148a0a8c2c502a115661198db681cf039c09d455781ae025a2a0c40d0336132a293c04d023914962908edf150114862ad855514f5146e275851c8a2b14542968539118d1456465852f14fd142653b853911890da61b488ba8a0f14a42998a7e871329dc1c48a7289e713cc01745058b8a35142f9450386aa0602280c317066903d607a8d9e89f714742ee812886b313941ae855b06b113e6025809089b7052c26bc5b501c51356030805f0bba148a00ec01d0022121c08e44d389d6052a266c55b0a291326030805d0b6a16a423644c78ab60c8c1c644bf8a8e17ba003c007010d12f6275817a897716d42d4846a892f139427c44858a4a16a429044838b8a17ca23fc543029511961f881f088c717a4244845488c3004400f85490a9a07ca22fc54b03ca0c461888aa888b313ac29144558f2612943cc44538c2e1a245aa414d836a0532228c0af0aed113e1ab8168837706ec0b7426b84d606dc0ac44398b863522218c5eb0bdd10a62e385e2883b139c27c441b8a7a37842f944198b8a178a1fec17502e6011c04a431382f6052c028831286571554273832b0a790fe6164810902ed0ece2a984e90a790e862a6808f04f107ee1d0817d078a02cc05883f903f61c7c19a85770e520ecc192855b05ce33421f8c54b0bdd07ee0fd83f1004a05bc1d083c5016602c46c987c306c20cd43fc84cd0fca0c9425b841683f707ec1d9c3a1076600940b780b1066a01f403d8cfd19c60c1468343f9877e1e8a1f8c17d077e0fe41d9802502de05f41df83c507e20bec38f80b30e4215cc2a98cd505ce34621f8c3b3004a05bc1d0807b0fe61c9c0fd8ce305e61d3c3ee81470e120ee608583a2876705f41df87a307661c5c297879e876705f41df83f10bb20fe41d983b887e305f41df80db07e20fe640082fb0e450fc60be83f1076714cc29c871d07560eca1f8c0db02fa0ee639385350fde0eac179874e875701e403e854b03ca09ea13ac07900fa0a8c0eb827482fb05f41d0c3a507421bba0bec17d074a0eac20c83b907f236141f8873687f31bb424284ad0e5d0fc61e280b30162176439a8577066a1cec2b0832519a20b9c68443b988320e941e280b100fa0ee43828247066a1c2c19283f0877310641f983c5016602c403d83b9028e0cd426783f907fa091c3e284b90ffd0ff603e807b19ba0b8c67243b987720ff4207c2470fad0ff620c83c5016201f419a83f199f20b9c66543ab875606163ee83a509461c220bec3ab02fa1fac24e87dc82fb0e94207817d08320f141f8818507fa1bea1f8c41b07e21bf220dc40f02fa10641e28d9307fb02cc058807b0f7a131c1fe440f82fa106c6c9840e8837364c3de440f8f82) (ReplayFast.packedGroup 6 0x2b6427385d10aaa124424a848f083512462aa876f0d6e1b9c29e84910e5515ae24f8966844303e42d683f6830f061c11083d88a9f1a9c2f243d994a20b5624f8a6284430fcc07c4187830e109c2f582210a9e0b541508d8b07b2127c33243d987b212ac51b43d98e5e257a16acd8b05aa127c32f84a10ea50b5616a84ab0c960bc44fb42d593fe0bc44af41878d1e03e41ec8187084a15142708157099e02dc20283df01f210942a284e102ae02346b4415782ae1aea0c3c63b0ad6061c16a860509720d3424f85cf09ce2b5c4b385550be6175c3734187958a248457085cf069a25e40e482c1030d18ee32b8ad48c0b127c55c456b8c762b621ecc0f907b2055c2b545638ac616122b5c3510916107e267841f09c50f6607c85eb044205d41ec837c88cf02bc2674427884e127c32e44278c8e2b121bec48b09c50c1e18383c085ab10dc21d8ab8822f109c20f80ba81f303e4233811706fa2c342b5846701f20df408b8b0d05aa1b7c07c811708ce112c564456b858a0b5617a897c822f0b54162811701f2119c2b542d5822e03e423382d50ad70bd434642d58dbe03e4233875c859b129450142cb85ea181208bc0f906fa119c34e40f986fa03e416286a3022e15ac4bf411781f216e416a811708de0a7208bc2cb05ea045a165c11705aa1a8c07c82c50d22261208bc37d0d4603e42dc82d50fd21fac16682cb022e1a8216ac2d505ea1a8c07c82c50e611a8e37786a301f20b143b246a38dde1a8c6c487ad01f11d7e44b82a112c91a8e35186ef85ea1e32351c0f9058a1d7c07c82c50f561e341be849d0dba172c377897b038a15f435147ad858a1d523d5c78d01f20b143cfc49d0e091e361be80f905aa16e416682cb093a1a843ee87db022f045c017836f0d0d03e63c680f88dfb043437e40f981f20df453744f38bba16ec27884f28f1b0bd407c878d128d1a466c4897112da12e42be89810cd61a423c6c6df069a03e439846d186de038a22bc02d03dd03e624e80f884cf22341508910838b071413340f981f2362422b46a391320a844bb40f986fa0d3407c845705ea1bbc4ba897b0dba15f44bb866b0da1115e07c834d05ea1d5207cc49d05aa0df422b82d506fa0d344908b0315c21e344bc81c9096e173c27385c1058203e439586a109fa2c1a22bc4570d4503e637286e701f21b2a3c6c37d16151e260e681dd005d1e1e17c88b08f070bd4450468b85ea1a2a3b7c2c10ba2080216ac2d506fa196a3b6c30706b91a6e34d89828e0b0be417a89348d2f1a5c4bc466985ea23aa133c5370865090612082668867178c6a5816a85ab0df4324421d843a0b521bec46708660df433486af159119a61be843308ce112e24f8aee86fb10cc1be864f0d5e2b321becd9306fa1abc320437d8866362c382837d093e112c3578ab6889710cc2f586531b16139c382837d093e10ec25c844b0d5e1db4567444b8866362c382837d093e1abc4b0437d92e2246c56d81c90b9e0b040c386af1575061e2738435030e1a94334837d08960b523b6c5d70dce1caa382c6af0cc718fc569459d9236127c48744339b26119c21986af0eb910ce21986af0d6510ce357859c81f310cc07c459d8eda1dbc24e84a50bd61904331859d0ca60724382872b0dca1a9c6c183c1157d1dbe35786a88baf0b042eb82008edb362c24e89448ecf1274252890c896b0434244814e88f712d423d453f89ce14fa3b2c49d12e91c1625287048ebb12943ae4761894a1274522475f893a23b23aac4a50ea91d7624e8abc8eb7127455f4755893a257a3a9c2f112a916262a785ee88d311a423584090995095e12b85888e9b0b141a6473f880a308239dc1df02891cde14b85848e63258424f89708e5f0bcc46a46a9893a1294563446788ce1aa4320472b8aaa17442f94169880a05a2391c54309791c862a181488c83190439045c78c96171a00bc017005a0dfa390ca35094e291a38fc1e10291187e17c861e8e3b14c44a54567928e159c4a0470f894a127c509470b85ea1bee17882f3116d1aee05886ba875b01e403f80a901660eb22cdc05b00ba04e2238c6fb08e2166c5284705893a2b0a37dca470df629ba37ec17306da04da37dc47314ad1a3e03d80250d1d1abe08684890d5e053a37cc47512851bbe4bc847512d51bb627485530a7d1b8e2ba851c88cf119c370c2c50dbf046407046dd8dba25ec259896e88cf1aa423386da8dbb12dc25a896a8c33186449d44c9816a132c26446db8da21a4236bc94f0a72224a36ac4b50ac20ea469b46d1894e12744ab46cf80f601f406646cd85960b34017460b8c160f821ccc5bf0731113e1ba844e89071554241446788ce362426246ab891217a2351cd8915c11a1620a8a6088cf119c35486a288f712dc507446788ce1aa4342446794b61b3435582f50bfe1b3c2aa837509421a843d687af0da20dec1b985bf0bd610f4233847b05b2041c36a85db005e0b2c2dd46d589de13ac0a646cf86ea1b3a366c6ab05ea17fc35486cf0aaa128435086cd0da32a4c25c85cf087617cc37382c1040213a46c18a9c8d9f128455042a98aaa1b4c36886b51a860aa424884828d572bcc35486aa8d9b10f423d80fc8d930bd434d46c78a46147c35ec40b01451aee0cd8d7e8d7315241ba814a89a715241ba84d28d631acc35846a98b7e1aa2359c4a5093a)) (q (ReplayFast.packedGroup 6 0x10340aa8123062215dc25e84eb04661b1a056c07900fe0f8203bc04b0a8601dc1ba867e80ef003402580ad005215a42a1800d0312052c27685b70b6a02b433a8153009600a407a860b00f200bc07f846900ee03dc09280d301df1a2c54640d3898a123419784670976034c6908ceb1a520c1424c898880ef03fc2a1800d029603d40aa80ef062a13b42d485b50ce6150c23d83dd0842093c265807688f7100c48a846c88d303fc2d485b70b6a11bc238812508d2055407b4189874a0622233c22b0c0a0c8c6944315891a04da0c4c00d009603d42a1867506e200bc07f80ad005216fc0c4831502f10c462d585ad01ed03d62a183790e3d00a62a185bf056216842f7859902960f5c01440ad809616fc27e404b801a02b415085430cea012c233844f0b7e10c42b480f5090e01e424140ad8b7e150c00680ad06c61a82069c31108f502560698094815b0ac4056444f89da0dcc0a5436385f21a0a025c543001a16fc02584eb062610c41508189865e175a025c5bf0a8600340258189089e0d8c264427f84fe27dc25589fe8993181c2f782390466001a227c2b1089d12ee3648602831305240bd84ed06fd012e2a1800d0b7e1c7c025818889330bfc18f892a88cf150c1bd871e889f0ba40568599084615da107c481097502b602b8599015a035c10743ef8882367a1cac10d0745074e27781d302f50c4617f86dc831317fc0c4422b8d3208ac57a4107820e28ca0c4c5ef02f205d410780ff031202e416fcc21000903d6086848709be05c407a814e803307a41ca400d801a00640ab42d393c211cc4f1427f893e197a137ce9b00e909b61b9843f01c501de2da85a909de11b41e2807684530c7c185420f8bde21140ba41b580a2052a057c0af056d006600c85430b7e17bc0ba81791b860d1a0c4c1931b3d00a60ca817502f201ec01480e91b86013c0028357005d006600c800d8a8616fc00685ee8033150c16f80190b7e150c2f7804903120d8c0028637052202520c4c0190b7e150c2f78049042e023c0f5802d035e0d1c1a58ddf000e02e46af4029805a00a46cf8499017205866af800482bb0464071806d8b72038200cc5ff0031015605684668033006402a80790a8616fc036831100920e540ca85ee80db01542a1814900da01542a1804903d613bc0a54107863a277203bc5a90b6a15fc03b40999b3e05ca045c2fb116212944594019805a01b400c854300aa13b40a081eb069a16cc1564087821605ca040c0d5089d01b62a185bf011e01b42f78161065e001203bc1b5099200ba036c0550a8613b40a081e502ad01a645e84a51185015e2cc86190b2501562ff804b042e01e42a185bf02ba12f402b808b03a6083c02a81950cde0dcc01780bb020e0b4a02bc2150c49015618a804b00f2150c0b185bf011e022c136826f041e0dfc55785990b260654043800500da126403a835500ee08a41228055145209fc0408057013201a41f78188872b35342ca83948bcb0c8c2f24625944a166230fc595069918163028a0a8c2b0d542ca4605894a288a12ac255026511463548662872b0414070415d82ba28941ca43e787ce05ea1e9c105005d0e560ae845106ae0f4c30a83948b2b0b1c164802e88a305742a185bf08a208542ca44518c0a17ba227c4510b290856025821487f7066409c415d82ba09bc30f831507f6113a30fc15d04de150c2df86068c33100421646078bde164c302cd9d0009057604786ad02b917961928998845712dc570415d8a8616fc0ae810d045617ba169c15502e508ae00282d302e505762a1822b04ee012c04782170b7e0dfc016815d000e17ba115c5e5021a08aa2f9c3f902ee0b1c01745e58096023c1bf802d02b5175e00285ee890735040178107029d107e08580de845b27c44f0847713cd08ae06f815681db08ac118822d043631b2075c0eb01da16ea0abc15705510f563428a3685531bec30c415785ea187a08bc187083e1d3413380f908de137c0ab84b109c60aa41d28425022e17843d487a107aa1e4a224c5551af1107e0c3846f083e0aa46c983d8883f03e423784df02ae107a1dac42509c509961ef8265076a245221ec49f14c10f5624184490dca1a9c20e42a98bd603e42e085ef09c6137c1ea815701fa10f415445a586da05ca2bcc9770942256a2b2c4a112b90aa620f84de830f061c1548d890df914f62d68d84855303e42438186838b14dc29988c8830f07140c3874d0c4a127c2f9426785ea25320e2c53d030e07142d282c50552099c27e82f50c95099e16285790bca23ac1808266855314f40e282c50551071629e8187069a15940e28669093e175a0e2c5e5093e18142e281c505ea0a8444c460585ea25ea2f2c5e50b8a07142bc82f50ebd179617a89688acb14f41a682a9830e0aa424f82f512ee15944bd42a98cd217942e582f512ca25a429982a90c2117964af8ac3158e072429985c508651596299857b05360c6c2b242a985360aa4219453d8c0a14f416285e5030d18160c3853d058a181a29ec53d093e18140c3834d05fe2512302c53d093e279229ec53d030d17ce17a89748bcb127c38245d785ea23b229ec34d0c0d124624f8976891f1e24554441b886e10d4507429b8aaa0a6c20c42a984be0aa2110c2f91411061e0c382210836169427e84268837061c11082c505aa2b544b38ad7158a) (q (ReplayFast.packedGroup 6 0xefc2b484f70aea12120a8c4eb016602c400d80a9025e0eac2b484f708b217641d3412f81520aec15b872303be360c1d340c5801e00ec062812f00fa01ec0a8817c818b003c01d812f00fa01ec0b380c503f605460b28316818b059c00783ab007604bc05982a901b603142bb81510b45059e007854b00f201f40f8412f80f201f4097854b02ce07c60ed827a825f02a4009806b047204bc0d5c30302f904be054812f0576150c0bd85a901b60e9a097c29300fa01ec31282b102fa0c6c18b85b70c4e05ec3fe88050fe620042a485610ade0ecc3db403b801e02cc058807d00f604bc18d803b0356059c0f885010aee0afc2d682e901b620043fe88050fe615bc2ea84e9071a1b9436584950fb907c60588332835700ec09780b100fa01ec280816582a216b40d5403b825e003c2df80b3016201f4012807b09d601bc0b7803b02fa14042d686550dc501be058807d00f601bc280412f825e003a0a8c0b30aee00940af86370a220542097c07900fa1b3c0be854b04f100ee03c807d07c9003e007803b0f4d01be2d6855e807702a4009806b00de02cc0588079004e004c03e802500f6036c2f485ad0bb2122c0978131091205c428080cf02be15dc1c1803b03e2080c11c8165040e1c0c3fc839b0ed5081e26483bb0eb1059603c807b02e21c040b28768840702cc0548013004a08ec2cb859303e6153421641f18bd204c419e80da80df02a4009806b00de036c2f4807b004a17640af807d016216b42808625091602a4009802503e20eb42a682bb047607cc09880e083e315c40f882030f6214a43d9420380fe080c40187e70ff61b543ec42038a521f8c24e87cc83e31f9424e87d082cf02a4126400f801e059c06281510a2206ae06d87f282a302cc2bb802502be01fc63a807d033a31f428687f0818b16b4012815f016201f403d8501019e03143f887ff0ee214441928c6e818b0f14012815f016601f42bb80c502a2067428887f9064a1daa0cecc6b0a7631f20a8cc7f0a763232062c02502be01fc6458c5505da31d2007c0b100fa01ec00780c5023f16b428040c5801e02c403e807b018a14742db8500818b03140598574818b0544062811f001e059c0588013004a06742dc846d06660cd41df83031b0613f40f987c708b6319a0cec07d001e02c403d8500818b03140a8c06f0f4d039605980b1099d0316062800f0162008c09480b30162008c03e802500f6177419985010b6e13ec2918575054205ba062c50b02ce01fc03d8c4d18ae315424d83f506a6031410186931c82081a062c07f18aa01e4622802700260f0c1e5838118a5003e6c1800e80b301640628e4280df02cc05884cb07e6133a01dc6cf0bf5003e402816700b201fc03c806f00fa009403d81f10e9e05443b983c5064a31446248c8b18b631fc07282e706a631bc0b782090466319401d81ab04c6003c0ce81ca846701f463f8079189208cc0eb8c8504c21ce20f8c2d10fde004c01282f10f161b3c31287730e4e07c419281c718c91896367828302f90c0e03e807b0605059e3128d8300f6317403c8c4b074a1c240b38c608c4b18ec31246478f6e0ea43ee463b816600942bb815f0c6f324c2878c728c4b1fcc012815f18e602c403e807b01b616b428082e31911168e03e8c8100fe3244649853b0ffa168c3f842a58a920a92167c02d00560b3a30cc5490295182e0eb841e89af0dd426b806487c72804254883c873f1a0420e432b87c60f7c1b3839f0655181e33e84a90946284a13bc1d704ed1816252889a8c0725ec251882a8bf70efc0be45d785f6225a134c3d704d116ae0cd84de8b4329242998a4e8aff152c0f284bc8ad3076c184c54b02f502561ba80fc807f00fc04a404980920c620b0c16106ae0012161c32505860c22127c54b049d158e2a4814880a702fc02945138ac6343c69885131a71158e2b18d0b0a1a34422b1c5110a1e34ca2a7c2f515110e6e192839a89fb1fbc39c81c90e9d13de05d802502dd0c2e019806684bf0b0c18540098356097c00444f181b20d2a264c4c90a2233d427b8d24899333c427b8d02836f06dc0b742e98a860ba224cc54704ed120e17c82f5126111ee0ef862715510fae0ef854307d605ea234c595005e0404070446789e20e44291435b8a86077c33a8d5502f605dc1ad804f020200ba1e3c5550a9e05aa1d9c6e50dd21ad430783b3078e161a231c11301bd10862d68aa887c316f42fd80da834f069c37443c185c615ba1c2c56f1cca0f0204dc09b04750cee2aa85c5068e0c6c19d86e90c1e158a1acc2351b6d0c4602e805b06210d061a082f50e850d063cc831508c612943dd810d0cf10c5602e805b02650c460868132860b129425486f6857b12c403b41898da60d9c0c4420580ba016c09981130919074e2e683588197193433040658a920af2005c54b03a500060658d7100ca002c00082048567010c0d9424f83b612f20c4c6a709fd05560eb8aa882a7013c1bf41258a8605ea091c487029d03de14c834081eb075c04f40d3890e137a03bc385083100a605c8574801b150c00680290097077c1f34029801a150c0258029011e076c32c4029809600342a185bf00ee10c401480f50ad2034a07ac543084a1644339861b07b9034e2a1800d009601dc21283bd01ea19d41b8802f0a86166415984e30b2203fc24084e11ad2) (ReplayFast.packedGroup 6 0x16cc1a582711b2d01861d9833f0b5a16dc2d985b9073a361c2e0802700de01840dd852303f50ece089833f0b72053a1d6c671074f044c6c4820d82e605e41b6820c873b0b1c19f41b38a920dd426d40eb8b8203ac22681b287370bd44a7412f85ea04ba0e2c39b038a142453a439b9512142429a88ca871b152425e438987120e2e252875a87132bc424f8aca870f298c24e8a6e870335040714345887627fa187c30f05ee0bec423430f90260be4403428583ae037a0adc15b10ca12a4550403383260c3c019418d88520a14376418383060634663433385ce333a18bc4af0956212a185ca3b095e214213ec197068e247a0fbc31703ed09d6212859907be03540ec426b8b5a16dc28f41d987be13e41ee4065812a16d403241b9864626aa06bc1db054e1c8419380d704f9061e1ce870883030bec45c40b1955e02c20adc4a7095e21ea097c60d12a1041e1f184ad094a2102078c0f1020d02e62db85ad08fa029c03081b90d8d0186030847d03020274244848708de0afc1c3812f02b6061c2e4843b093a29c405c84b91af6117453385730d3d061e24e8a5682b71274535412f825e1274587412f813a060423782bf070e04bc21d849d04c209d42e784a108ba2a8c34f8d7b0ae62c32097c49d15cd02e62508a3880c3061c030847d014602cc081809d081202e405386bd03021224243846f0b82299452d8a6302b6076452e8a5f14c629942cb826b118214dc097426b8b6e16b428f85b30b720ac4199834483b316dc2d6830a82b7298452f85550afa34ec52e8d7b07a904be28285b70b5a147c2cb8d350a76348c0ad815904d61b342a381d9025d0c2e391851f0ab2165a088c22b1615040e0818110830f11f42438380822f13d408b408589ea061a021c043010902fe05f830a86ef0aac24c42698bba119a0c8c1911ba5035e06b82688567016c1594345837615641a280df06ed0e0652a8a65096e296a1bbc7050d2d06ce02681b2840f044c1034295852a15742c2432d865a03e2157c2af06950da62ad8d7686bf0d7c1a3429d890e0a721a9c5f51566161a196c54d08610c7e24384e2862f0c5c58a856116310c5e2aa855b162507de58b8b1d0aa62c6a08fc1f7023d069e2ad856f034e145a176c1930665083e29e8aa8841b00fc099406380c6083203dc20f00f50a0636285f8841f066c748806100ba066c20684cf041e1354206857680030fa4000407b833605d42a0840d099e01ec2ba8281076d08ce202823285b3018430a42c3918a0da445e42bb8aaa14fa15bc31d064a27ca023c175008e05ca154c2470dd909ee089814f0b7210fc220878902ed09de14f81e5040509d62448b1084c712ec34d426184562c4212dc8c70a522312031c21b00c509364f882f112a108360318219041a31a20ecc54703b21962125c1450b6e05da11cc37701c508d62a6827c84670d5c6af4227895a213a112c5bf07e1081e23e82d88407152c0a041f1848e0b0a0e5c0ff06d506de151834a8317169409941858b5a0d320b8c1e3023605da0b6c6790f31059e0178d410da105962a680f882a3192432d414d832605c20a3c3890716141c544414385ea252209fc47508ee27f2097c1b70ab209ea094c4071abd047e149823a823b02e42bb4107832e04a2079c4d914ad021611a8084819f151c15382768183179408340b1809e0472056c04500d5018e0318cf30462318a031c225044e31ea019c0f30181003e00780330f2d006e08c83a2801f003c031801b0f2d018e1d2802302da1bd201dc03b0e59003e00787a30a661e72029c795094a1e6a011c549004500ee37887850efa1de43ab824700fe01e403e807b010632bc65083a9028e1dc2019c4a1093a1e441de879a80470dd4056401b893e1e52004c0d10011003e3d3800f004e008c00980251b060532007c0cf06061d6400d80cf00de014c007806300661e2c01d878080df0c0c13a817c8067014c067801b001e018c19b80330f4e00ee0588303065a00940af80b300fe01f403d823d0776075c08f80db0bb6133c2bb85130076349c24d806f0e6500ce05880cf06060cdc1968053004a057c00d8209001e018c18e823d0066075c39a82470fe1014e6c18052806701e403e8cad006602fc03f807d1a3a096c68d4053801e006c06783030ee6142c1688209016201fc03c807d02fa097413a81d70f160cb413d831d0a9a1ff43db812f00a6092c1e68d1c825f01fc03c86471961014e05f803300a6184c0c581cb19ea096c67b40cf8036033c0c2411f99ce144466f40cf819e04bc3c7811f0eae02c419880b3004a0f1406d83250bb2176c0af84cf0ef6105c3be412f8162033c08f83310166009409782f10e7a0c7c1e280db0bb2176c0af84cf0e8e105c3a4412f85e21d4208fc0b100fa01ec31c40cf816201f403d80db023e189200dc00f025e02c409f807d00f60ccc06d85ad0bb6033c11880b10166133c01181290666006c05484f70e261ca4388871b0e320c7420b413f827e360c0fd413f816201f403d86cf0c4e1402097c00f04621c9a062c13f028618f2037c40f0ec500ee01d850f0a1a33ea01dcd1f0a2233fa007c00f0076031427580b30162006c0548151025e15a436784f700dd04be0a8812f09d602cc058807d004a01ec367806f0a0205bc2d682b10dc5054627580b30162006c054815102fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1240808a6f0d2a0bfc024810114de27c43d382f7003a107c1a688cb03ba16e41e284a7094a29043688a5082030bfc02489f10f4e0bdc465810107b1059e164803e82b712b452940498092056c17a843b004205b20adc04902b60bfc02482f905f61ddc45681011072053625689e08203121c13d40778a8a3c5202ec47909bd0126021804905ea0bec150889305220d1c085834d01be0cd402e814c808f0d1c14883350336064c270862f02ea011c18c405d858e363a024c04305fe007420f85c3069a16cc16482c7007e01241ca815d00a2059c1b14049803a0bfc20f85c3069a16cc1648195007f05e425f8243009200fc12a84e08087017420b804300ba26a454683250f4e01dc0868d89067229640b98a6f0bee04f437282fd1b2901de17f80430042010c08c805d0f4e27c417b815d01be03844658051039a16e41648167053a1a8202ec05d02020bd421d405d82020174097814280bb010c08081e300ba03b419282f50e8a362419c8943128e0fc425b807683c70bfc080c043004204020adc2f90c0d040608082f903c50406021820502020be4010815a8203010c0108043020204640dc825f08de0fa40a7425f8b96178c36982fd04be0be44f9807709262792102c43d06dd040602180210409010e1ec804301e6010c02fc49f00bd03b617a8952810f0dac524404382da010c1ec81010b41010e1ec8043063a0d7c20c86d305fa03b4043899c81db106436982fd01da021e6ca813d010d0d7e529849f14c90c76237810b083e0ebc09d42b7874a07ce1af84de8087010c0b6c16d03e5010e15b804308de00740c8c173032204da021c04303720cbc695848102a2065617c80b98e1e2782021c043032a02e41ee846108c902e602181c501720656085831c80870adc22a804303720cbc0ca8d2a88cb12b45284195832a0f761ee884a88c30be416940b9837202e222ac04308de06e405c82b7856e0dba05cc0b9032b12b40ca40b990b62164427884d097201da021c1b9065e0d34164841f0c16042c0b981911b3e04cc014804304d6051c05c413582f205cc10b819102690c760bc8173042e115215bc3d905f2056a0dcc1b9056e26220dcc31d0371117617a86da88ab0644099444d8942290221dc43b103d11162988a728043044c01081ba83471a940d1853e887b0bec4628113004110ee2518944882f105c42c442990a212a453344178946298a0f1c839094627920e8c46301c2078c0e885b90da20f2a17fc2ff0499103e40484af11750856086848702f2138c10a812085ff0bfc202c2f5125d0fd624e8a6287e31be44a341ed80a207b21f4c11900d90f960c9817287c714dc29588c687bb2164239884c862f035404b40eb862e28d2008c01101d506ee00881ba82070044081435f80220d7a1eac0110c5509ee008827a84ef004413b43d3802213ca0b3c01102cd0a7e008829e86b700441ad43cd8022187a1e5c01108d100660088018878b00442ca43c3802217ca1dfc0110f110a9600882a48673004419c4245802209120c7c011031d0eee0088d68876700446a643ad8022111205dc011017500be008802e870300446a042ff85fe13321b7c60914ed0dae2568850868312b42558848867f06fc0b54315894a295a183c4e50ba60c1a188c4a514d90c16256885685670bec45e4259895628fa11fc4a514cd089e085836a840b0be44c441f3909606562518a44831316f46a4416d893e089a080c1010a6610f20adc9ef0a6627c2080c49f14b903ce17a894081db127c4cf40ab820202aa05bc45b01e502ae008848e80bf0bd44a2405d85ea24aa02dc36f01f9007e008811507a5007600e89f105ea042c497401d803a042c266401d85a20bfc126401182b6017402d813901da02ac392805f00b608f400881df0b7e065400e83110f7612ac1c087b4803b03b4055872500be016c11e801103be05b400e8314802302ac182823f01da1c94151805f00b608f4008801f03e60acc383805d00b604cc0898188815702ac2cd40b583ca152c1f340ab81560acc05a848108fa096205ac0ab0566081419f8793095a1bca055c0b7016a02ac1a08481099e1382055c305047e065405b80ab00be016c008801f075a0ac4151823d085e07cc230828e875b03b417a870c870311842f74305869608fa12cc3050f3103b602f805b01da08240ca80ab00be016c008801f04b20ab41c0806284b3082402f805b04b2018a1d3c335068d0e06138838105710966008801f04b207aa1cec545055909660ca8011003e09642324381873207ba19fc4870b350cce352835c846b023c11a423f8eea0be411f42b380ba016c0858132847f056c3d24189895a1eea0adc5e90912122c22a40b98666341a030c2f5103d00862e0833f01be0ecc03085b90b6616b42db82c9037e11bc243848900421e2415980b906221e640b6805f02b6172c2f181890da61a9c33d84fe831312a437f415b847e148c158814680430ecc243833f0b720a1436883a700420a840c4815b0a6619b20c4c3b30912121c19f85b90da20a141d64021850a0cfc2dc86d1074e0ecc24484870ce2172c06f81dd050a0cfc2dc86d1074e00841d9848708de06fc030839d0cda178c0c48380837706ec030833f059216e41ce811301be038c028802f04da07b20fbc1f71a5d07ee67e8219190506ee08980df067e) (ReplayFast.packedGroup 6 0x37c0a983550a36048c01483a6824712f42a480f280930074150805f0bbe012200ec5df003901b6089806d024503b607683bf01bd075616380ed04720f12084c39b03aa193c123810883ab075412389b5093a26da0f4c75d159107563598acc837b0d144fe416d82da235c25388ce8363044c1e441af83360cd2055c0ab05d5065e1a3818181ce065c09c414983ba0e3a025c04b1419024e2a3809306ed045617c82cd143d03ce17c80ba803f033c0ee81cd003d033e55480df022a0f1200fc3c5003e038205dc623095a18a204dc2f90301012e02588fa80bf0b141c6809e8097262c0f88a0680570c7425683188023004401581b10bbe051c18280bd009614b401580110362026c51f81b10022177c0158147060a02ec255805e8137177c0a3809b0609012e008802b035e075401580110362177c0a385490095026e0ef81bd029100ae0d8802b02ce00ac2ef81b10022026c07c80f2805706c406783eb005607a4298840e83d300440678543009606c2015c1b1019e150c007802a80970bec02588c6819f004406781e90a560c2a0f4c85303ab12bc51e40cf8362177c0248011013609ec067852b0851033e5348d870715026e04d80b504dd026e06781d7054e026a0dec2c91b4500ae1f381e903aa0a7401583ca81af151c06b41b180220bd41b7836b0bbe0a8417f41af90a614b442b40f3801a012202fca4b0a5a293a008c0f30022017c2ef857f1b0e0122079c5df05fe0044079824f052206ba079c5df05fe0fc4008c1bd01e6177c008801d00be021c6c381b0837b0f8c079c05f0bbe004400e81bd00be07fc10a80f283ff017c2ef8011003a134c22e40f38022017c2ef801d01e606f605d81ba81e7017c2ef8011003a134c030c2f500c203ae257893e8023017c0de867306f6003c391801103aa150c22780f28023177c17f81bd002203ac0dec5df0092017c6c383e300be00841ee41b189d6003c0ef824b06f60dcc1e183c501da07fc6f181bc82c3015427040bd83be107a05dc00f04960b946d18373058e03b202ecd89021a0832008c72300be17042a18431036219cc2ef800d002202ec007831f01a610ac2c68245068500462e08543086219cc2278723001e13ac2ee83c900ba081400880bd098616cc2808160871b2aac1174269890612bc40e4259895e120a0a1c005073103ce1e280ed01c103ae391805f01aa177c00682f50d1103560ef81ba80ef121c1da405f828601dc02f824f0afe06ba02fc14300be01dc5278539117a03540ef841f01aa017c03b8a4f0a7222f40a181df097a152407540d581e6017e0a1805f01aa09a41c640d580be01dc0a18259071a077c1a582b901aa3b021c6c259083e017a12cc2590a72017c0a1838d03be07a40ea84eb001e0f2c1ca840e871b050c25e85490299096603b805f028609640ef82fb1191096603b8143097a152412c42ed83be0e32159c4ad103d06be17a86d680ef050c3918077035e177c310826983be021a0d7c1430e4606bc0ef80770bbe0034256830e845f03241768aac835f01dc2ef8143001a12b417a82f9103902ee2c9855904d101de0a18723052201dc07981df056501de0a180bb0562177c00680cb00ee053205dc1430a861c8c0d781d502de19cc05d822e84d316442818484835f0bec0d7422f8726169c15641af8286150c2ef800d0ce61c8c05d805109d616fc6d481eb073a08bc0d7827501d202742b68e990bdd02ee14881430bbe003413482b101960c9c27585dd040a1c8c33980510a86003c03b842b06fe0b6c05d8391098617c2134c14309d6177410287230ce601442ef800d07d2105c1bf8db704d1105e2a183711abe09d21f4c1430bbe0034065439d85ea18120a1c5df003a17840a1839d07d20f8a1cec2910287177c1ce8049149212b4428874d0285059e2e1834d0216107c2d98166873b177c0248085082e177c02485eb073a053220bc3e307bb0a841ee43f18bbe0a4400e43e98bbe0074024829101ea021a1f1c5df05fd0f761ee8537060225221eec2f511250f4e49b84a712610e6e3b3859c872b0dc430c439389d611641aa86c686df1c7444941498a9205221b5c94f0a5a252a125c1df04950d06220834086bf1d84536434183c2073c017413b8276369c271418f868e137c0c784e2863b233c257880c863312ac405424b801e051412584ed09de03b2182c5df0a2a23242988a7c84f30e040818122844b0014112413f827e28442398a00845f150c23f822f02f5024e0498278853f129445e429d801e00bc14f837108fd0526007814906e20a9213dc0e90a8a186c13a426f87c61114462425f826e04e40208d5284ab185c21642058ada0e4c28e416d894a12ac468412f800e09ba08dc80909462302076c11b01d9042624f84a5137d03a62a2862c817b03a405e40ed821200ba043c2f905f622b200ec0ed010e010c00e812f0a6600843a683050b4103b60b6839b02da03b400e833b04cd078e17a8566832b19144a0416d803a010c0b680210e9a0c14527416d808603b400e80210e9a0cec42a84ad1499056e22183d2829b0d040754087803a010c17a8949058a00841a6808681db03b400e814d10b600840ad414d8e9a010a00ec2ff003a010c17c88391b0e053200ec04305fe007417540438092010c20b404788ca2162021c049070e040402380428203)) (q (ReplayFast.packedGroup 6 0x84000806f1b46077c17283ad0b5a16dc098812b08d600e40a2402b80420ebc0008d9302f90086010834d00560b5c16282c9004200040998127013100ae20f8021805616cc554800100420fcc02081d703ca0a44019402b869600ac0b88041869606ac01080010902063a015c02100020d1c2408139024e00aa010c021019500e602782d88067071401a400789c6137c06e824907fe10ba000c0010762001a000c10b000100ae04f8334800f00040858006800300840004015822a02ea000c02b00020ebc02040018056170c0038001021e2aa42d682c701b616dc09285b3066e0a44150834b068e0ad40b780330122018c121832105860054008812111a500566778ce91966005464740018056001c1508000800f05541a3400180560a4409f802b0696156400380010b16186c067400180560004074814c800f00ac148834b0002156416b804d0b8600e4024856d0b16014404e86bd0a32001c12840519d320ab2024c4850b2213842a1840903de00b405140398b1e16342f78485013a001a000c12d00560d1c1a58929056a0a44555804d066e170c24680db1b06169c1cb806900a61ac41248039014a091400082310436317c6398c4f18ee02dc63c400180a208646898d0d1a2e33b4664845b000100e62c88667009207bc01680a7007208c410d8c5f18e631c463e8c47189e31ac63b834f07da1434145817f00b100e62a2813502d2014410c8d131a2e33b426c81830071014663d82e718b1010606f8041054205da01cc0c700a2190c73e80bf00ce00e465540cf800e0ab2035c3af02f1012622b83828057041c01583af1552037c163810f09e201ac02480cf02be08ea067c3af01be043c04f84f100d604c409580110bbe08dc0c6819708e100ae083816115520b1c015804902be08f2015c16115520b1c0b78063033a00ac06f810f15520b1c04f80ce82c306740b081df03ca04fe0c0813f068505860ce81e5020e177c246834b03be0ae406e8160833b00740834197868e16ac19a418d99a60b9c68a417d813e010a083c107008d05e606f804102ef13c403540cf8ac6033c1b8817d079504fe09c827d01cd04d60bb8135043604fa0bbc231043207ec68c853b1a1d05c613882ac82ab03840a9c0f1026504562928114827f067463a4107820e032a028c0c70349013e027805101bd04d664a8c830a76325a090c4a111bd04562cf8a8a820f0d2c245820f006e065a010c02108c502ee2908a868117017c411849f1041017e25684a312bd006e17c801b13d9012e08981d080370be400d83e3040e0554045805f020e0bec05d804a820f022c00d812107c6081c09f8106811704541f1801b021602f43a6808b090204d2045c3e3022a02f400d82070115045600d812102e20452025c8b10092012c0d681d480bf055402f83e2822b045400d815307c504561f1801b02160454240874d032104561f1841f037e00442e5801b040e177c11684330229055609083e302aa033e1d580ce82ab006c090815502e304fc00e4155803604841f1822702a7081c08340cf83ca033a0a7c5df001904fe24083b482430be4090412985f622ba090c27f06c6006c6c481b10251006e17c801a819f152455485b705920b1c0a0837106f200ba01fc1e90eba112a01dc4ab1215009e41384a312ed006e2ef801b019e06340b8803b05f6054c00d80cf031a009c0b8803b03be027c1698049007e04fc05dc4ad107100fe1d5828502aa117c08783c506e202ea01dc487022600fc0a7826d024216e4220837500760ecc0bb412985ea09a2013c179019e063409480270036177c17d8153861e12b4458402783be054c3908013004e0ef41bf417982f204a209dc48702760482094c18d019e006c2ef82f502ae207406b812904b1063600d818d037a210c2568a02837b00442e58171031a06f40f886d305a6178a0f8c4e70d4e1b2c0b582bf065106f620d81bc831b05c40bcc06d019d00ee181803a82e30bd400d881d09461c120a9c35b03be16dc09240cf8036181a01fc3ab03ca033c177826d06f60f1200dc01b080a170c08580e1083e05e40b985b3059200fc1b68133042e02f400e413f82e208840c68a04827b0c942bd401b8b9600442ef801b027e0bec0f885e30da61a9c09e8153094a188405e88b083e300442ef8a011422098c45984350216038406f8049017a0afc0df8a21143e13a43b641538bbe12943108a03067e037a09ec10b05ea1294499401b9a7a043400885df05f6054c13188b302ba006c0708d87050a05cc1b38a1f057e264447e813d083a091c14686a482a70bd400885cb021a177c2f186d302a609b400d81570e820f4c1ba84d706821a1a0a9c6a7021a00440f8807303fe0d9c20e877f02a507fe0ae879e82a70b2c0a980e083e3277c25089e483db006c0f640c9813e03240df82408037057400d8373003107b6143811903da0572094c54304ea03a4062812883ab23ec5048a050552262a0b8c98b048e23ea067c3f9019e080c2db817082a716e40ea4123890e0ada055c2c501550006063800081ab0314152402181aa0082062c4ed072901ce21f86d080e301cc062405980e20162067c3ab04ed006600c80ce81e715240bd4049809203cc0aa85b3087103ce02481b70092075c231860b01e5012602484eb03be1cec39184bd0a9202f4231809f0842) (ReplayFast.packedGroup 6 0x22f201ec3610c7e0d8406d85db011e360c015c23f086a12940278a690582139401e401981260064038802b00b20d844f384a91072129435789e080e30bc4015405985e20bd44f8402d8ab617446a181a1005a15ba01ec55b0ba2080413986e7078100b6171802c805724bc015894905ee224c17c895112a60c8c1b08947007a12243aa403d92a60284186894b011e156c2728529070a12dc1408073037e047a015c92f05f225440158361128d00ae3a284d1094a1b6c03289408033007c043805905ee232c00c83611185006600f805905ee233402c82f7003e026446385d50e2e024c191855b098e1bac0e0802b016a222c14c80f706a6067c20a8809003222ea015c05905ee007c04c88c70126131c374860f0dce07f437282fd0d4e156c19185d50e2a231403d825b09ca125c0df802b005a161414a8453069e00f404f841f0826034417081a9114a202403882288133007c043805905ee232c2ec8d85003e0256244829e80b3007c0438093115a27c404a89e913e601844f585d907ee279c02c8d84812b024c04a80b511f1025604a89e7003e021c4f8809900b3122402c4099803e021c4f888ad13e6174405089eb0ab614bc4f9801f115a0a5c39b86c10d7e07d46a185f5063603240dc4095803e021c4f8848b1b0a16b41a68839095a2784089813a81270254049894e812b153c35585e9149e122c1884093803e000446482f713dd023e049808f128501de15181db00ed024e17a8a590bd21aac24583151485024627580f30091023e00f88bf00020bdc4f1408d85ea022e46582f312a10216008801a81071fac032407b918a232445688c7119a0c8c1c2400b818a072c005802f03ce035203bc235009101ce2e681a6809b121c13c83810099016e243805a80df247c05784ce80db0364056406580ca13bc35c4065818a040c0d9405b80b601941a0809480c719040ca84510d62153404781c701260caa030c5350b9a156c04186c30b0a087c04c4059894a2782020c5530081014648381c912a5013e2948a68807714a45254039807200ec4874027927e12ac4a0401180020044013834b05220a8c0378058804f00240278027056e11bc1a3805d00e60abc1fe8193010a0e9a027c009004e017402740278012009c0918027001204346c4817306da04dc23785cb01f201441b3806107ca0d1a028c39f04cd009e004804f068e0adc18d846f00a2009c31782bd00d901460048117009e002415b846f06960a4c1a383a703361384208806305ea0142031c2570c21013e02782a100c5013e1a58293013a0bd435884510536013a031c063094a0242030c17307de038a023c5a704a5009e31784250a8a0e94158863106920914046807a8013004401380090bbe026c00f80ee804f000417a86030013177c004804700121c1417a82f909462072004c00105ea1a24000800908de018404585c505ea2534069831f076a12c420884490e9607ca004c00105ea022c19b8061129a0024013807700b1009e19b82f5129a00240518026801304f4004408b8116000417a82fb1125028e03085450562109431885510c3a36aa04ec5df03c5022e00f82f50115026610981d28013106436c860f0da61ad42e284330aaa0a6c15d8583043e0022037c2f500dd024617a85d680c30244030801f01320be409440918bbe018404c801f012102660008060812710441e34091895e0c3a041c4e503f207f42fe835c80ff020c1d48cb480e70bd42eb84ab05f62252037c94d067601b617d878280b710fc02d40678556024a026c37301f901260088049009a0bd400d80670af101ae151860080cf2534033833b0ac901360a7804c80cf25dc19d897a80b30bec02c406385f60bd444d405985ea2272029c1c307a101462488964809f25942528980809b0184024c41f0002177c023c049003e0c3c25680468093007c0dd801a808f0bec3c34041834605aa00cc0c5003100e625384a5121100ce00f81ec805b139428b4029881a133a010c3fb01cd007e019802102ce00b400f80210066042c2458190803f007c2b880330002006c19780c1017a00e200fc0330e9a00cc1a6801f00660b24085841f02e60db4099835904d600a46cf401f8066170c02085eb06060b1404f82eb003e0774082815a80830084019810b09020642010c0330e9a00cc023800100660084024800d020100860108041006601340278001065e031400d80490071013e00081b8809b010417680011b060402020c033017a00cc000832f009a001402085c3064204641428588809b0d5c020c041006500860198021008f0ee400f40218066011c205835502ba18cc000801b0182102c1978021072215da023c001065e01340028033008e0ab402783db1d81013e019834d021616e42db83a306ca007a026c0470bce01346d98652809b00cc03f801f0002006c1ab815d02a101260c280da808f012423d8047006605241a6810b0b7216dc25a832106ca0e8c1e640498066000405e8100808f00cc03f801f06ae01060ae8640806700cc016c09f060602ac01680f5058a00040ac822e8073051c0fb4021891a11c426280211a5100ce019806d06c2000400d80468067032c000832f0226118c07081cd0b5a0b240198d990182061c07680730ce100ce000801a805717341b440218456098408884b315d90006010802b00d6))) (q (q (ReplayFast.packedGroup 5 0xc9c2ab873f001e0d2c00d40238026000c1f9800d01ae1304261873f05620f5418b8034802b004c001873f0a8613742c88599005a10341538015004a130c01183d4802b137400a402589ba000c2a18591081a16fc014819b004d004e001873f002600940cd8224804b009401480131dfe0a24001873f0b7e19441988224802700e401280130a8601bc01785990332137412f4039868e17fc0d7402f80aa3bfc1dd4025876e150c2df82dd0856000c39f85430b7e05ec111802b0bdd004e001873f01ca0fcc00980250756055a012c0030e7e03941f980130047003403c803480270034054807d00ce01e40098025000207ac02487dd0f6e1ff4393874f0e12014c39c40038c5e109400a800d0c5e10942a185bf00721c8c2f780470b6216bc2d98003004608cc01740398c5e10942a182651252166201ac01b001f003c39c87090ffa1edc03f87dc8063021c465402f8a8a0f7c04081d8805b0ac419340158a86199c206863480170054005825d019619040008195005a15142a481650d6204241af803f03920bd40a88d83071214a4020402d800206541f082f502a1002e00a80cb005e0e6c005802d02a2004401f402d873616f4065802f002a0cb40c4800b007e00c4034802d06be14d40008062805b0aac016403180d60a0a017c015007206dc0b682f30002171a00ac0b905e20052016c2351bda0e8200ac195003e0bdc03440038b5e15a42d7800b0a960314184814b000624a41eb8217064e01d404480350b02024a001c00300da37c2001c5af0b4e00ac20183cf1abe101c2c8851d002a000a015c0051b6e04ba005c3a50015009e16f85ee804716fc0a085ed0b750076465800105ee27c200cc02705ea00740158a410f4e00642538a6f0672109a00ec02b0046007400c87a705aa294419c83868047009c17a802300560f62011c019000200ac013808d0046016c17a83f50105009e00c8001005e024c0158951003a0bec449802d004e16fc1a38031063614942b88c1e804f00044a8881f00ee0174013402f803200040758163003200040158951003a0bec449868900021d1402d805e805b00ac00c800112a2007417d88930e8a02440f081cf005a251c02689410566000404881e10e8a073c026834b056e00dc240818b01fe00bc0628026805b0064000802b12a20bec449801d000212a440f8755049e13ac35c805c8057006400086ab06c2065401580db06c21aac2d385bd00621902015c01900021aac1b080db0bb6023c6c18093007a00b421a802b150229e41608051060d00b65298a49149600ec481802d03920cca01ec0190d56360c049803d14a629245258061036e) (ReplayFast.packedGroup 4 0x6400182d105ea005c04588c3012a17a200bc0190006005c223800a802f006417a85430006005c3d3805914a217fc174802d0562019420080571b72095200bc2f100321aac15089e0802b005c00a8948802f007c00088c505ee27a200ac01905e20bcc4f482a11189004e0088262801f17a4003c4890015001617989788007150c00185a7051d000e0018543000e121c00a817b0296004c1bf800500020a441508da8800b150c00a8003000e121c1898143000a150c00a814b0006001c243801306fe0c4c0bd82db0902122c00785bf001a00ac2dd820b02a500162a180150006001c2438313002e3a3c00240178b7e001c24080030a86121c16d8015001e052c557801f02f6122c009837f001a149c09980c303b6005c0ac85bb01e2033416740158b5e0e62009c1b502f5001e00384de801f001c00185430b7e003c0bd87210b5e16dc2d4804501a60842007c543006e166421180030b7e17bc3008026800f005400385e90019001e001873f0a86008c0098015001e001a009c02f0166133a003c543000616fc0cd811d000a001c2c9400f80460154001801301ae025c2a18039002a007c39f86730142006c007802f033606640028d97016204da011c543000616fc2608023064e164c2158025048a009a012c00307e6003400980d70046)) (q (ReplayFast.packedGroup 3 0x19da005c00705f60bdc0098a0a800f0014011800a800b001c17b8005125d008e6cc81130679001e00882090e160b44002c005000e17a417982fb0046128c4144023800e0bcc15b80228027127c0024007800e0bcc17d80050026008e002849d128d004e243856a800b0bec009800100220012009c2f713c9001e245800680231aac005c3610015002600585df001213d400886e1008500462ef80110f3e004a010c01700421abc08d40218016008c08d801706fa122c0128351091605d410b8020804b008c1b6825e8047364c00b40038006006200bc03100020234449400f85a20064001801704120c04007808a802f) (q (ReplayFast.packedGroup 2 0x2c531844d002600544828a8509ce00044a881c905822a342e8800714c619ac08b8a5110b210dc07d821c8027002c000800f12a1002e4f882f7049a007c00b4007800e007c00e400592a2007c0028020800f25440078042800b00140008007000a0824005811302760bec17b8a230f16129c4fd804b0066) (ReplayFast.packedGroup 1 0x2200140008085002900060018007002a001400c800f003600340008688800f0024002c019000a001c1488058800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31917 : (runProg 6 (evenMask 217) (s31917,get4 s31917 0) p31917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h64 h76 h80 h87 h91 h94 h100 h109 h116 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s31917 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z5610,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u71 Z2013 71),Z6492,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3320⟩,⟨⟨Z247,(R Z5050 u127 127),Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2275 76),Z6822,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3633⟩,⟨⟨(R u76 Z469 76),(R Z5246 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1409 28),(R (R Z5832 u109 109) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2607 u116 116),(R Z7586 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4100⟩,⟨⟨(R u7 Z713 7),Z5400,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u100 100),Z6188,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2897,Z4452⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4942,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z5633,Z982,Z982⟩,⟨Z2059,Z6604,Z2059,Z2059⟩,Z3378⟩,⟨⟨(R u7 Z310 7),(R Z5087 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1207,Z5735,Z1207,Z1207⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6920,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3754⟩,⟨⟨(R Z515 u12 12),(R Z5290 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u27 Z1558 27),Z5964,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2662 u116 116),Z7682,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4176 u117 117)⟩,⟨⟨(R Z779 u12 12),(R (R Z5526 u36 36) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1873,Z6264,Z1873,Z1873⟩,(R u121 Z2951 121),(R (R Z4502 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5661 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5130 u36 36) u100 100) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5764 u109 109) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2432,(R Z7073 u80 80),Z2432,Z2432⟩,Z3827⟩,⟨⟨Z603,(R (R Z5353 u36 36) u100 100),Z603,Z603⟩,⟨(R (R Z1630 u30 30) u64 64),Z6036,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R Z2743 u54 54) u61 61),Z4264⟩,⟨⟨Z868,(R Z5561 u109 109),Z868,Z868⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6340 u80 80),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),Z4596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1079,Z1079⟩,⟨Z2222,(R Z6786 u80 80),Z2222,Z2222⟩,Z3546⟩,⟨⟨(R u1 Z389 1),(R (R Z5171 u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5794 u109 109),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z7329,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3880⟩,⟨⟨(R Z651 u109 109),Z5375,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1701 65),Z6108,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2836,(R Z4390 u109 109)⟩,⟨⟨Z906,(R (R Z5588 u36 36) u100 100),Z906,Z906⟩,⟨(R Z1975 u110 110),Z6420,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u28 Z3091 28),(R (R Z4648 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4909 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,Z5614,Z970,Z970⟩,⟨(R u71 Z2021 71),Z6516,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3325⟩,⟨⟨Z270,Z5060,Z270,Z270⟩,⟨(R u7 Z1143 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),Z6849,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647⟩,⟨⟨Z476,Z5258,Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5836 u109 109) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z7604,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4116⟩,⟨⟨(R u7 Z720 7),(R (R Z5509 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),Z6208,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2904 u54 54) u64 64),Z4462⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4950,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z5644,Z986,Z986⟩,⟨Z2072,Z6636,Z2072,Z2072⟩,Z3386⟩,⟨⟨(R u71 Z318 71),Z5108,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5740,Z1222,Z1222⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6953,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3778⟩,⟨⟨(R Z545 u91 91),(R (R Z5309 u117 117) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1569,Z5980,Z1569,Z1569⟩,⟨Z2667,Z7791,Z2667,Z2667⟩,(R Z4188 u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5530 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z6284,Z1879,Z1879⟩,(R u121 Z2955 121),(R (R (R Z4510 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4991 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R (R Z5666 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u46 Z2147 46),Z6722,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3495⟩,⟨⟨(R u7 Z340 7),(R (R Z5135 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5768,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7225 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3833⟩,⟨⟨Z615,(R (R Z5357 u36 36) u100 100),Z615,Z615⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6052,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u126 Z2815 126),(R Z4284 u109 109)⟩,⟨⟨Z882,(R (R Z5565 u109 109) u127 127),Z882,Z882⟩,⟨Z1928,Z6356,Z1928,Z1928⟩,(R u57 Z3021 57),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5013 u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1103,(R (R Z5688 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2238,(R Z6804 u116 116),Z2238,Z2238⟩,Z3563⟩,⟨⟨(R u65 Z418 65),(R Z5191 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5810 u127 127),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨(R u57 Z2518 57),(R Z7375 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3884⟩,⟨⟨(R u46 Z656 46),(R Z5381 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1729,Z6124,Z1729,Z1729⟩,Z2849,Z4400⟩,⟨⟨Z910,(R (R Z5592 u36 36) u100 100),Z910,Z910⟩,⟨(R u7 Z1984 7),Z6436,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4914,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,Z5618,Z974,Z974⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,Z3351⟩,⟨⟨Z294,Z5075,Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5717 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2297 46),Z6863,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3663⟩,⟨⟨(R u76 Z481 76),Z5274,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1495 u94 94),(R Z5852 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2623,Z7622,Z2623,Z2623⟩,Z4136⟩,⟨⟨(R u71 Z742 71),Z5514,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z6228 u116 116),Z1805,Z1805⟩,(R (R Z2925 u116 116) u128 128),(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4971 u109 109),Z35,Z35⟩,⟨(R u28 Z990 28),(R Z5651 u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2081 u100 100),Z6656,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3422⟩,⟨⟨(R u71 Z324 71),Z5117,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1226,(R Z5746 u127 127),Z1226,Z1226⟩,⟨Z2401,Z7003,Z2401,Z2401⟩,Z3789⟩,⟨⟨(R u76 Z587 76),Z5341,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6004,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2675,(R Z7821 u116 116),Z2675,Z2675⟩,(R Z4221 u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5538 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z6300 u80 80),Z1895,Z1895⟩,(R u121 Z2959 121),Z4532⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4996 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z5670 u36 36) u100 100),Z1047,Z1047⟩,⟨(R Z2185 u110 110),Z6755,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3503⟩,⟨⟨(R u7 Z344 7),Z5141,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5772,Z1288,Z1288⟩,⟨Z2454,Z7264,Z2454,Z2454⟩,Z3858⟩,⟨⟨Z623,(R (R Z5361 u36 36) u100 100),Z623,Z623⟩,⟨(R u1 Z1666 1),Z6072,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2825,(R Z4312 u127 127)⟩,⟨⟨Z895,Z5578,Z895,Z895⟩,⟨Z1954,Z6380,Z1954,Z1954⟩,(R u57 (R u27 Z3031 27) 57),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5032 u109 109) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R (R (R Z5692 u36 36) u100 100) u127 127),Z1115,Z1115⟩,⟨Z2243,Z6810,Z2243,Z2243⟩,Z3594⟩,⟨⟨(R u65 Z427 65),(R (R Z5223 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5818 u109 109),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u121 Z2547 121),Z7492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5390 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1744,Z6148,Z1744,Z1744⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4408 u117 117)⟩,⟨⟨Z914,(R (R Z5596 u36 36) u100 100),Z914,Z914⟩,⟨(R u7 Z1992 7),Z6452,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3231,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4929 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R Z5629 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2053 u36 36),Z6588,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3357⟩,⟨⟨Z298,(R Z5080 u109 109),Z298,Z298⟩,⟨Z1197,(R (R Z5731 u109 109) u127 127),Z1197,Z1197⟩,⟨Z2308,Z6889,Z2308,Z2308⟩,Z3690⟩,⟨⟨Z485,(R Z5284 u127 127),Z485,Z485⟩,⟨Z1499,(R Z5869 u117 117),Z1499,Z1499⟩,⟨Z2656,(R Z7632 u116 116),Z2656,Z2656⟩,Z4156⟩,⟨⟨(R u71 Z749 71),Z5519,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u100 100),Z6244,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2930 u116 116) u128 128),(R (R Z4486 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4979 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R (R Z5656 u36 36) u100 100),Z1008,Z1008⟩,⟨(R u57 Z2093 57),Z6680,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R Z5126 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u87 87),Z5759,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2413,Z7055,Z2413,Z2413⟩,Z3806⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5346,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u28 Z1611 28),Z6020,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2684,(R Z7842 u116 116),Z2684,Z2684⟩,Z4248⟩,⟨⟨(R u65 Z851 65),(R Z5551 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),(R Z6320 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2963 121),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5000 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5678 u36 36) u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2194,(R Z6762 u116 116),Z2194,Z2194⟩,Z3522⟩,⟨⟨(R u71 Z366 71),(R Z5161 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5788 u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2463,(R Z7295 u80 80),Z2463,Z2463⟩,Z3862⟩,⟨⟨Z646,Z5366,Z646,Z646⟩,⟨(R u65 Z1694 65),Z6092,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2829,(R (R Z4376 u36 36) u100 100)⟩,⟨⟨Z902,(R (R Z5583 u117 117) u127 127),Z902,Z902⟩,⟨Z1966,Z6400,Z1966,Z1966⟩,(R u121 Z3046 121),(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5697 u36 36) u100 100) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2269,Z6815,Z2269,Z2269⟩,Z3613⟩,⟨⟨Z440,(R (R Z5235 u36 36) u100 100),Z440,Z440⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5826 u109 109),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7569,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4084⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5395 u109 109),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1757,Z6172,Z1757,Z1757⟩,Z2878,Z4428⟩,⟨⟨(R u27 Z919 27),Z5601,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u7 Z1997 7),Z6472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3235 u61 61) u64 64),(R Z4708 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4728 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u87 87),Z5611,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u71 Z2016 71),Z6500,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3321⟩,⟨⟨Z267,(R Z5051 u117 117),Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2278 76),(R Z6827 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642⟩,⟨⟨(R u76 Z470 76),(R (R Z5248 u36 36) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1412 28),(R (R Z5833 u109 109) u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2608 u116 116),Z7597,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4104⟩,⟨⟨(R u7 Z714 7),Z5401,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u100 100),Z6192,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2899 u54 54) u64 64),(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4944 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5636,Z983,Z983⟩,⟨Z2064,Z6612,Z2064,Z2064⟩,Z3382⟩,⟨⟨(R u7 Z315 7),Z5102,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1219,Z5736,Z1219,Z1219⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6923,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3756⟩,⟨⟨(R u76 Z520 76),(R (R Z5291 u109 109) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u27 Z1560 27),Z5968,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2663 u116 116),(R Z7685 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4180⟩,⟨⟨(R Z780 u12 12),(R (R Z5527 u36 36) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1874,Z6268,Z1874,Z1874⟩,(R u121 Z2952 121),(R (R Z4504 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4985,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z5663 u36 36) u100 100),Z1025,Z1025⟩,⟨(R u121 Z2123 121),(R Z6712 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R (R Z5131 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5765 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2434,(R Z7173 u80 80),Z2434,Z2434⟩,Z3828⟩,⟨⟨Z605,(R (R Z5354 u36 36) u100 100),Z605,Z605⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6040,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R u126 Z2809 126),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨Z875,(R (R Z5562 u109 109) u117 117),Z875,Z875⟩,⟨Z1924,(R (R Z6344 u80 80) u116 116),Z1924,Z1924⟩,(R u126 (R u121 Z2998 121) 126),Z4604⟩⟩,⟨⟨⟨Z141,(R Z5008 u117 117),Z141,Z141⟩,⟨Z1082,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1082,Z1082⟩,⟨Z2224,Z6793,Z2224,Z2224⟩,Z3547⟩,⟨⟨(R u1 Z392 1),(R Z5174 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5795 u109 109) u127 127),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z7330 u116 116),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3881⟩,⟨⟨Z652,(R Z5378 u117 117),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z6112 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2837,(R Z4392 u109 109)⟩,⟨⟨Z907,(R (R Z5589 u36 36) u100 100),Z907,Z907⟩,⟨(R Z1976 u110 110),Z6424,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R Z3092 u58 58) u64 64),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4910,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z5615,Z971,Z971⟩,⟨(R u71 Z2022 71),Z6524,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3326⟩,⟨⟨Z287,(R (R Z5061 u36 36) u100 100),Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),Z6850,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3649⟩,⟨⟨(R u76 Z478 76),Z5261,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5837 u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,Z7612,Z2613,Z2613⟩,(R Z4120 u127 127)⟩,⟨⟨(R u7 Z722 7),Z5511,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),Z6212,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2908,Z4464⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4951 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z987 28),(R Z5647 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2076,Z6644,Z2076,Z2076⟩,Z3388⟩,⟨⟨(R u71 Z319 71),(R Z5111 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z5741,Z1223,Z1223⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6963,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3784⟩,⟨⟨(R u76 Z574 76),(R (R Z5328 u36 36) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1577,Z5984,Z1577,Z1577⟩,⟨Z2668,(R Z7792 u116 116),Z2668,Z2668⟩,Z4200⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5531 u36 36) u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R Z6288 u116 116),Z1885,Z1885⟩,(R u121 Z2956 121),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4992 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R (R Z5667 u36 36) u100 100),Z1041,Z1041⟩,⟨(R u46 Z2154 46),Z6724,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3498⟩,⟨⟨(R u7 Z341 7),(R (R Z5136 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5769,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7229,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3835⟩,⟨⟨Z618,(R (R Z5358 u36 36) u100 100),Z618,Z618⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6056,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R u126 Z2816 126),Z4304⟩,⟨⟨Z885,(R Z5571 u127 127),Z885,Z885⟩,⟨Z1931,Z6360,Z1931,Z1931⟩,(R u57 (R u27 Z3022 27) 57),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5014,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1105,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1105,Z1105⟩,⟨Z2239,Z6806,Z2239,Z2239⟩,Z3566⟩,⟨⟨(R u65 Z421 65),Z5198,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1352 27),(R Z5815 u127 127),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u121 Z2535 121),Z7392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3886⟩,⟨⟨Z657,(R Z5382 u109 109),Z657,Z657⟩,⟨(R Z1734 u36 36),Z6128,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2850,Z4404⟩,⟨⟨Z911,(R (R Z5593 u36 36) u100 100),Z911,Z911⟩,⟨(R u7 Z1986 7),Z6440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z3157 121) 126),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4919,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z975 28),(R Z5625 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2038,Z6576,Z2038,Z2038⟩,Z3352⟩,⟨⟨Z295,(R (R Z5076 u36 36) u100 100),Z295,Z295⟩,⟨Z1182,Z5718,Z1182,Z1182⟩,⟨(R u46 Z2299 46),Z6868,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3665⟩,⟨⟨(R u76 Z482 76),(R Z5277 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1496 u94 94),(R Z5864 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2632,(R Z7625 u116 116),Z2632,Z2632⟩,Z4140⟩,⟨⟨(R u71 Z745 71),Z5516,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,Z6232,Z1808,Z1808⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4975 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,(R Z5652 u127 127),Z997,Z997⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,Z3425⟩,⟨⟨(R u71 Z326 71),Z5120,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1227,Z5750,Z1227,Z1227⟩,⟨Z2402,(R Z7014 u116 116),Z2402,Z2402⟩,Z3801⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5342,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6008,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2677,Z7822,Z2677,Z2677⟩,(R Z4224 u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z5541 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z6304 u80 80),Z1897,Z1897⟩,(R u121 Z2960 121),Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4997 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1049,Z1049⟩,⟨(R Z2187 u110 110),Z6756,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3505⟩,⟨⟨(R u71 Z361 71),Z5146,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R Z5773 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u46 Z2456 46),(R Z7288 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3859⟩,⟨⟨Z625,(R (R (R Z5362 u36 36) u100 100) u127 127),Z625,Z625⟩,⟨(R u1 Z1672 1),Z6076,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2826,Z4369⟩,⟨⟨Z897,(R Z5580 u127 127),Z897,Z897⟩,⟨Z1957,Z6384,Z1957,Z1957⟩,(R u57 Z3032 57),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5693 u36 36) u100 100),Z1121,Z1121⟩,⟨Z2245,Z6811,Z2245,Z2245⟩,Z3596⟩,⟨⟨(R u65 Z430 65),(R Z5227 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5819 u109 109) u117 117),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u121 Z2548 121),(R Z7499 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5391 u109 109),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1746,Z6152,Z1746,Z1746⟩,(R (R Z2874 u87 87) u117 117),Z4416⟩,⟨⟨Z915,(R (R (R Z5597 u36 36) u100 100) u127 127),Z915,Z915⟩,⟨(R u7 Z1993 7),Z6460,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3232 u61 61) u64 64),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4933 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z979 28),(R Z5630 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2054,Z6592,Z2054,Z2054⟩,Z3372⟩,⟨⟨(R u7 Z304 7),Z5081,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,Z5732,Z1203,Z1203⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,Z3691⟩,⟨⟨Z486,(R Z5285 u109 109),Z486,Z486⟩,⟨Z1553,(R (R Z5871 u117 117) u127 127),Z1553,Z1553⟩,⟨Z2658,Z7653,Z2658,Z2658⟩,(R Z4160 u109 109)⟩,⟨⟨(R u71 Z751 71),(R Z5520 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u100 100),Z6248,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4488 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4980,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5657 u36 36) u100 100),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z6684 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5127 u36 36) u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1232 u87 87),(R Z5761 u109 109),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2423,Z7056,Z2423,Z2423⟩,Z3823⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5350,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 Z1612 28),(R Z6024 u116 116),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2735,Z7847,Z2735,Z2735⟩,(R Z4252 u127 127)⟩,⟨⟨(R u65 Z853 65),Z5552,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),(R Z6324 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2964 121),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5680 u36 36) u100 100) u109 109),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2207,Z6770,Z2207,Z2207⟩,Z3524⟩,⟨⟨(R u71 Z367 71),(R Z5165 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5789 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2472,(R Z7298 u80 80),Z2472,Z2472⟩,Z3866⟩,⟨⟨(R Z647 u109 109),Z5370,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1695 65),(R Z6096 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2830,Z4377⟩,⟨⟨Z903,(R Z5585 u127 127),Z903,Z903⟩,⟨Z1969,Z6404,Z1969,Z1969⟩,(R u121 Z3047 121),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5039,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5698 u36 36) u100 100) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2271,(R Z6816 u116 116),Z2271,Z2271⟩,Z3619⟩,⟨⟨Z459,Z5237,Z459,Z459⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5828 u109 109) u117 117),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7571,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4088⟩,⟨⟨Z705,(R (R Z5396 u109 109) u127 127),Z705,Z705⟩,⟨Z1758,(R Z6176 u80 80),Z1758,Z1758⟩,Z2884,Z4436⟩,⟨⟨(R u27 Z926 27),Z5606,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u71 Z2007 71),Z6476,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3317,(R Z4712 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4732 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z5612,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u71 Z2018 71),Z6508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322⟩,⟨⟨Z268,(R Z5052 u117 117),Z268,Z268⟩,⟨(R u7 Z1139 7),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,Z6830,Z2280,Z2280⟩,Z3644⟩,⟨⟨Z472,(R (R Z5256 u36 36) u100 100),Z472,Z472⟩,⟨Z1461,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1461,Z1461⟩,⟨(R Z2610 u116 116),Z7602,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5402 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),Z6200,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2900 u54 54) u64 64),(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4945,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z984 28),(R Z5639 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2070,Z6628,Z2070,Z2070⟩,Z3384⟩,⟨⟨(R u7 Z316 7),(R (R Z5103 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1220,(R Z5737 u127 127),Z1220,Z1220⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6934 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3775⟩,⟨⟨(R u76 Z523 76),(R Z5294 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u27 Z1566 27),(R Z5972 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2664 u116 116),Z7769,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4182⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5528 u36 36) u100 100) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1876,Z6272,Z1876,Z1876⟩,(R u121 Z2953 121),(R (R Z4506 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4987 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1027,Z1027⟩,⟨(R u121 Z2125 121),Z6714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R (R Z5132 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R Z5766 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7185,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3829⟩,⟨⟨Z606,(R (R (R Z5355 u36 36) u100 100) u109 109),Z606,Z606⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6044 u80 80),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u126 Z2812 126),(R (R Z4268 u36 36) u100 100)⟩,⟨⟨Z877,(R Z5563 u109 109),Z877,Z877⟩,⟨Z1925,(R Z6348 u80 80),Z1925,Z1925⟩,(R u57 Z3019 57),(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5009,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1088,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z1088,Z1088⟩,⟨Z2233,Z6797,Z2233,Z2233⟩,Z3548⟩,⟨⟨(R u1 Z398 1),(R Z5188 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5798 u117 117),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u57 Z2509 57),Z7334,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3882⟩,⟨⟨Z653,Z5379,Z653,Z653⟩,⟨Z1706,Z6116,Z1706,Z1706⟩,Z2839,Z4393⟩,⟨⟨Z908,(R (R (R Z5590 u36 36) u100 100) u109 109),Z908,Z908⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),(R Z5616 u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2023 71),(R Z6528 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3328⟩,⟨⟨Z288,Z5063,Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R (R Z5707 u36 36) u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2289 u100 100),Z6855,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3651⟩,⟨⟨(R u76 Z479 76),(R Z5269 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5841,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2619,(R Z7616 u116 116),Z2619,Z2619⟩,Z4126⟩,⟨⟨(R u7 Z723 7),Z5512,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u36 36),Z6216,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2914,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4967 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z988 28),(R Z5648 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2078 u100 100),(R Z6648 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3390⟩,⟨⟨(R u71 Z320 71),(R (R Z5115 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5744,Z1224,Z1224⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6973,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3786⟩,⟨⟨(R u76 Z576 76),(R Z5336 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1600 u87 87) u91 91),Z5988,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2671,Z7795,Z2671,Z2671⟩,Z4204⟩,⟨⟨(R u1 Z823 1),(R Z5534 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z6292,Z1888,Z1888⟩,(R u121 Z2957 121),Z4526⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4993 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1044,Z1044⟩,⟨Z2171,Z6748,Z2171,Z2171⟩,Z3500⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5137 u36 36) u100 100) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5770 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2452 u127 127),Z7262,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3837⟩,⟨⟨Z620,(R (R (R Z5359 u36 36) u100 100) u117 117),Z620,Z620⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,(R u126 Z2818 126),Z4306⟩,⟨⟨Z892,(R Z5573 u117 117),Z892,Z892⟩,⟨(R u46 Z1933 46),Z6368,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u57 Z3029 57),(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5029 u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1108,(R (R Z5690 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,Z3589⟩,⟨⟨(R u65 Z422 65),(R Z5200 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1358 27),(R Z5816 u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u121 Z2541 121),(R (R Z7421 u80 80) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4056⟩,⟨⟨Z663,Z5383,Z663,Z663⟩,⟨(R Z1735 u36 36),Z6136,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2857,(R Z4405 u117 117)⟩,⟨⟨Z912,(R (R (R Z5594 u36 36) u100 100) u117 117),Z912,Z912⟩,⟨(R u7 Z1987 7),(R Z6444 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3197 126),(R Z4672 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4925 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R Z5627 u109 109),Z976,Z976⟩,⟨Z2044,Z6580,Z2044,Z2044⟩,Z3353⟩,⟨⟨Z296,Z5077,Z296,Z296⟩,⟨Z1191,(R Z5725 u109 109),Z1191,Z1191⟩,⟨(R u46 Z2300 46),(R Z6872 u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3666⟩,⟨⟨Z483,Z5278,Z483,Z483⟩,⟨(R Z1497 u94 94),Z5866,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2634,(R Z7628 u116 116),Z2634,Z2634⟩,(R (R Z4141 u36 36) u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5517 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u100 100),(R Z6236 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2928 u128 128),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4976,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R (R Z5653 u36 36) u100 100),Z999,Z999⟩,⟨(R u57 Z2086 57),(R Z6668 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨(R u71 Z327 71),(R Z5123 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R Z5753 u109 109),Z1228,Z1228⟩,⟨Z2404,(R Z7025 u116 116),Z2404,Z2404⟩,Z3803⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5344 u109 109),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6012,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2679,(R Z7840 u116 116),Z2679,Z2679⟩,Z4236⟩,⟨⟨(R u65 Z847 65),(R Z5543 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z6308 u80 80),Z1898,Z1898⟩,(R u121 Z2961 121),Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5672 u36 36) u100 100) u109 109),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2188 u110 110),Z6758,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3519⟩,⟨⟨(R u71 Z363 71),(R Z5149 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5784 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u46 Z2458 46),(R Z7292 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3860⟩,⟨⟨Z626,Z5363,Z626,Z626⟩,⟨(R u65 Z1689 65),Z6080,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2827,Z4371⟩,⟨⟨Z899,(R Z5581 u117 117),Z899,Z899⟩,⟨Z1962,Z6392,Z1962,Z1962⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5035 u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5695 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2248,Z6812,Z2248,Z2248⟩,Z3609⟩,⟨⟨(R u65 Z431 65),(R Z5231 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5821 u109 109),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2560,Z7532,Z2560,Z2560⟩,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5393 u109 109) u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1755,Z6160,Z1755,Z1755⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨Z916,Z5598,Z916,Z916⟩,⟨(R u7 Z1995 7),Z6464,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3233 u61 61) u64 64),(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5631 u109 109) u127 127),Z980,Z980⟩,⟨(R Z2055 u36 36),(R Z6596 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3373⟩,⟨⟨(R u7 Z305 7),Z5085,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1205,Z5733,Z1205,Z1205⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6901,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3696⟩,⟨⟨Z491,(R Z5286 u109 109),Z491,Z491⟩,⟨(R u27 Z1554 27),(R Z5872 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2660 u116 116),Z7654,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4168⟩,⟨⟨(R Z754 u80 80),(R (R Z5522 u36 36) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1817,Z6252,Z1817,Z1817⟩,(R u121 Z2949 121),(R (R Z4492 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4981,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5658 u36 36) u100 100),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),Z6688,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3446⟩,⟨⟨Z334,(R (R Z5128 u36 36) u100 100),Z334,Z334⟩,⟨(R Z1233 u87 87),(R Z5762 u109 109),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2425,Z7059,Z2425,Z2425⟩,Z3824⟩,⟨⟨Z599,(R Z5351 u127 127),Z599,Z599⟩,⟨Z1614,Z6028,Z1614,Z1614⟩,(R (R Z2740 u54 54) u61 61),Z4260⟩,⟨⟨Z859,(R Z5558 u127 127),Z859,Z859⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6328 u80 80),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5005,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z5681 u36 36) u100 100) u109 109),Z1076,Z1076⟩,⟨Z2210,Z6772,Z2210,Z2210⟩,Z3528⟩,⟨⟨(R u71 Z370 71),(R (R Z5168 u109 109) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1339 u94 94),(R Z5791 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2485,Z7320,Z2485,Z2485⟩,Z3868⟩,⟨⟨(R Z649 u109 109),(R Z5372 u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1698 65),Z6100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2832,Z4380⟩,⟨⟨Z904,(R Z5586 u127 127),Z904,Z904⟩,⟨(R Z1971 u110 110),Z6408,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z3058 121),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5040,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5699 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2272 76),Z6817,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3620⟩,⟨⟨(R Z461 u12 12),Z5240,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1405 28),(R Z5829 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7576 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4096⟩,⟨⟨(R u7 Z707 7),Z5397,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u100 100),Z6180,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2885,(R Z4440 u109 109)⟩,⟨⟨Z940,Z5608,Z940,Z940⟩,⟨(R u71 Z2010 71),Z6484,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3318,(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4908,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5613 u117 117),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2019 71),Z6512,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3324⟩,⟨⟨Z269,(R (R Z5053 u117 117) u127 127),Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),(R Z6837 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨Z473,(R (R (R Z5257 u36 36) u100 100) u127 127),Z473,Z473⟩,⟨Z1464,(R Z5835 u109 109),Z1464,Z1464⟩,⟨Z2611,(R Z7603 u116 116),Z2611,Z2611⟩,Z4114⟩,⟨⟨(R u7 Z719 7),(R Z5413 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,(R (R Z2902 u54 54) u64 64),Z4457⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4949,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z985 28),(R Z5643 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2071,Z6632,Z2071,Z2071⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R Z5107 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1221,Z5738,Z1221,Z1221⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6937 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3776⟩,⟨⟨(R u76 Z526 76),(R Z5307 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1568,Z5976,Z1568,Z1568⟩,⟨Z2665,Z7779,Z2665,Z2665⟩,Z4184⟩,⟨⟨Z811,(R (R Z5529 u36 36) u100 100),Z811,Z811⟩,⟨Z1877,Z6276,Z1877,Z1877⟩,(R u121 Z2954 121),(R (R Z4508 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4989,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5665 u36 36) u100 100),Z1032,Z1032⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,Z3489⟩,⟨⟨(R u7 Z339 7),(R (R Z5133 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R (R Z5767 u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2449 u109 109),(R (R Z7200 u80 80) u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3830⟩,⟨⟨Z609,(R (R Z5356 u36 36) u100 100),Z609,Z609⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6048,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R u126 Z2813 126),Z4280⟩,⟨⟨Z879,(R Z5564 u109 109),Z879,Z879⟩,⟨(R u46 Z1926 46),Z6352,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3020 57),Z4616⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5010,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5687 u36 36) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2236,Z6803,Z2236,Z2236⟩,Z3550⟩,⟨⟨(R u65 Z415 65),(R (R Z5189 u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5800,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u57 Z2512 57),Z7363,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3883⟩,⟨⟨Z654,Z5380,Z654,Z654⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,Z2840,Z4396⟩,⟨⟨Z909,(R (R Z5591 u36 36) u100 100),Z909,Z909⟩,⟨(R u7 Z1981 7),Z6432,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3120 u92 92) u128 128),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4913 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5617 u109 109),Z973,Z973⟩,⟨Z2024,Z6532,Z2024,Z2024⟩,Z3335⟩,⟨⟨Z293,Z5066,Z293,Z293⟩,⟨(R u7 Z1148 7),Z5715,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2296 46),(R Z6861 u116 116),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3661⟩,⟨⟨(R u76 Z480 76),Z5270,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1485,(R Z5848 u117 117),Z1485,Z1485⟩,⟨Z2620,(R Z7621 u116 116),Z2620,Z2620⟩,Z4128⟩,⟨⟨(R u7 Z725 7),(R Z5513 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z6224,Z1791,Z1791⟩,Z2920,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4968,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(R (R Z5649 u117 117) u127 127),Z989,Z989⟩,⟨(R Z2079 u100 100),Z6652,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3413⟩,⟨⟨(R u71 Z322 71),Z5116,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1225,Z5745,Z1225,Z1225⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6976,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3787⟩,⟨⟨(R u76 Z581 76),(R (R Z5340 u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5996,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2673,(R Z7796 u116 116),Z2673,Z2673⟩,Z4216⟩,⟨⟨(R u65 Z840 65),Z5537,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z6296 u80 80),Z1893,Z1893⟩,(R u121 Z2958 121),Z4528⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z5669 u36 36) u100 100),Z1046,Z1046⟩,⟨(R Z2183 u110 110),Z6751,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3501⟩,⟨⟨(R u7 Z343 7),Z5138,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u91 91),Z5771,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7263 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3854⟩,⟨⟨Z621,(R (R Z5360 u36 36) u100 100),Z621,Z621⟩,⟨(R u1 Z1663 1),Z6068,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2821 u117 117),Z4308⟩,⟨⟨Z894,(R Z5577 u117 117),Z894,Z894⟩,⟨Z1951,Z6376,Z1951,Z1951⟩,(R u57 Z3030 57),(R Z4630 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5031 u109 109),Z194,Z194⟩,⟨Z1114,(R (R Z5691 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2242,Z6809,Z2242,Z2242⟩,Z3591⟩,⟨⟨(R u65 Z424 65),Z5222,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1359 27),(R Z5817 u109 109),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R u121 Z2542 121),(R (R Z7466 u80 80) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4068⟩,⟨⟨Z683,(R Z5389 u127 127),Z683,Z683⟩,⟨Z1743,Z6144,Z1743,Z1743⟩,(R (R Z2872 u117 117) u127 127),(R Z4406 u117 117)⟩,⟨⟨Z913,(R (R Z5595 u36 36) u100 100),Z913,Z913⟩,⟨(R u7 Z1990 7),Z6448,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4928,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R (R Z5628 u109 109) u117 117),Z977,Z977⟩,⟨(R Z2052 u36 36),Z6584,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3355⟩,⟨⟨Z297,Z5078,Z297,Z297⟩,⟨Z1195,(R Z5730 u109 109),Z1195,Z1195⟩,⟨(R u46 Z2304 46),(R Z6883 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3689⟩,⟨⟨Z484,(R Z5281 u117 117),Z484,Z484⟩,⟨(R Z1498 u94 94),(R Z5868 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2635,(R Z7630 u116 116),Z2635,Z2635⟩,(R (R Z4144 u36 36) u100 100)⟩,⟨⟨(R u71 Z748 71),Z5518,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z6240,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2929 u116 116) u128 128),(R (R (R Z4484 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4978 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1002,Z1002⟩,⟨(R u57 Z2089 57),Z6672,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨(R u71 Z329 71),Z5125,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u87 87),Z5754,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2407,Z7037,Z2407,Z2407⟩,Z3805⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5345,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨Z2681,Z7841,Z2681,Z2681⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5544,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6316 u80 80),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R u121 Z2962 121),Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4999 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5673 u36 36) u100 100),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,Z3521⟩,⟨⟨(R u71 Z364 71),Z5150,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,Z5786,Z1322,Z1322⟩,⟨Z2459,(R Z7294 u80 80),Z2459,Z2459⟩,Z3861⟩,⟨⟨Z628,(R Z5365 u109 109),Z628,Z628⟩,⟨(R u65 Z1692 65),Z6084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2828,Z4372⟩,⟨⟨Z901,(R Z5582 u117 117),Z901,Z901⟩,⟨Z1963,(R Z6396 u116 116),Z1963,Z1963⟩,(R u57 (R u27 Z3034 27) 57),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5036,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5696 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2254,Z6813,Z2254,Z2254⟩,Z3610⟩,⟨⟨Z436,(R Z5234 u127 127),Z436,Z436⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5822 u109 109) u127 127),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2576,Z7533,Z2576,Z2576⟩,Z4082⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5394 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1756,Z6168,Z1756,Z1756⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨Z917,(R Z5600 u109 109),Z917,Z917⟩,⟨(R u7 Z1996 7),Z6468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3234 u61 61) u64 64),(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4940 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z981 28),Z5632,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2058,Z6600,Z2058,Z2058⟩,Z3375⟩,⟨⟨(R u7 Z309 7),Z5086,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1206,(R Z5734 u117 117),Z1206,Z1206⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6919,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3718⟩,⟨⟨Z493,(R (R Z5288 u109 109) u117 117),Z493,Z493⟩,⟨Z1557,Z5956,Z1557,Z1557⟩,⟨(R Z2661 u116 116),Z7672,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4172⟩,⟨⟨Z774,(R (R (R Z5524 u36 36) u100 100) u109 109),Z774,Z774⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,(R u121 Z2950 121),(R (R Z4496 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4983 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5660 u36 36) u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),(R Z6704 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469⟩,⟨⟨(R u7 Z335 7),(R (R Z5129 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5763 u109 109),Z1235,Z1235⟩,⟨Z2427,(R Z7070 u80 80),Z2427,Z2427⟩,Z3826⟩,⟨⟨Z602,(R (R Z5352 u36 36) u100 100),Z602,Z602⟩,⟨(R u28 Z1623 28),Z6032,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2741 u54 54) u61 61),Z4262⟩,⟨⟨Z864,(R Z5559 u109 109),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6332 u80 80),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1077,Z1077⟩,⟨Z2220,(R Z6780 u80 80),Z2220,Z2220⟩,Z3545⟩,⟨⟨Z387,(R Z5170 u109 109),Z387,Z387⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5792 u109 109) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7323,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3875⟩,⟨⟨(R Z650 u109 109),(R Z5374 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1700 65),Z6104,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2833,(R Z4389 u109 109)⟩,⟨⟨Z905,(R (R Z5587 u36 36) u100 100),Z905,Z905⟩,⟨(R Z1974 u110 110),Z6416,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3071,(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2274,Z6820,Z2274,Z2274⟩,Z3632⟩,⟨⟨(R u76 Z467 76),(R Z5243 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1407 28),(R (R Z5831 u109 109) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7577,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4098⟩,⟨⟨(R u7 Z710 7),(R Z5399 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),Z6184,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2888,Z4448⟩,⟨⟨Z947,(R Z5609 u109 109),Z947,Z947⟩,⟨(R u71 Z2012 71),(R Z6488 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319,(R (R Z4720 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31917 ok31917)
