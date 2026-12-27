import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40718 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 82470351978518) (lf 90117)) (node (lf 1026915284114751620) (lf 1026906483658653724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1116992771199860790) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 137999849701414) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 106507) (lf 3342703) (lf 792724800862027814) (lf 106507)) (node (lf 130303739076749) (lf 900814488306286632) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 954875279644983372) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268774) (lf 5682263782215928414216) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1117024657037197352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 1053967664244621408) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905708437720) (lf 74773770584072) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15944730714125) (lf 128655343566906) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341497) (lf 1053936879261270060) (lf 12819341497) (lf 12819341497)) (node (lf 12913288357382577635406) (lf 1130485979774369812) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3227927) (lf 6051225691885624573972) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3539277) (lf 738678306798600224) (lf 1204359)) (node (lf 1035927981061849222) (lf 810733703289798684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028745) (lf 954865382027067450) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642281) (lf 138003608223786) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835717) (lf 1105960) (lf 8191264187117543702566) (lf 112711552835717)) (node (lf 7449600047) (lf 837769590141796392) (lf 7449600047) (lf 7449600047)) (node (lf 12396644405983100600336) (lf 1053954471447314508) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16175169712) (lf 5903651732698609958920) (lf 16175169712) (lf 16175169712))) (node (node (lf 117108525670533) (lf 14362001448) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 7527109346167288709164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 1035953267077333092) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523735135) (lf 666609715362562060) (lf 8523735135) (lf 8523735135))) (node (node (lf 8117414157133615939724) (lf 13691240524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 8633995059783214399540) (lf 4765294659) (lf 4765294659)) (node (lf 794657) (lf 137998775959574) (lf 794657) (lf 794657)) (node (lf 3244321) (lf 6493992585651732906004) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 747687705076613156) (lf 2483134469)) (node (lf 31338833158153) (lf 900805695837372444) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813212455107) (lf 1035930177333149754) (lf 113813212455107) (lf 113813212455107)) (node (lf 1126029664987136202) (lf 1130511271360757822) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1302667) (lf 119856096297000) (lf 8191327243009885143088) (lf 1302667)) (node (lf 3557187619) (lf 1026930672914726952) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 1080980467258097748) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 6494001586253917896712) (lf 2056419) (lf 2056419))) (node (node (lf 100615985488019) (lf 128654404042796) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 1130485978969063432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 6125039685380314759180) (lf 3252619) (lf 3252619))) (node (node (lf 1297089471455658000) (lf 14362329174) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 97926681079912863791333380) (lf 9150611980239078457396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 1130507970409906202) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375405) (lf 81370840121364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3506533) (lf 8191237164420267802660) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1035913683048071196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1080973869248675912) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 1130534361910591562) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 401425) (lf 119856096346202) (lf 8781650079365475319864) (lf 401425)) (node (lf 11363446580124630417428) (lf 119855223881768) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002018649834406084) (lf 1117010363788755030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798679) (lf 792708308187611144) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404369013426299748362) (lf 109963377180726) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1548445) (lf 8634058105779951190060) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 1103463281961631756) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 792710504929165324) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 15301853284) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 900819989488533558) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1130525562998865952) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 6125057705276382412822) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 7231844337501482516506) (lf 155659)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1026920779055136822) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 1130507971215212582) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155211) (lf 3424627) (lf 7453313359374526644262) (lf 1155211)) (node (lf 1062952877965025420) (lf 94564442800168) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449862223) (lf 1026932871938179148) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 666607514460258312) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 6862999537914772619308) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568621101206) (lf 1053968763756265568) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905573990584) (lf 999873891047030792) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1279039888305586188) (lf 116561655005256) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819308705) (lf 6863008549512073887796) (lf 12819308705) (lf 12819308705)) (node (lf 1004422578034032798) (lf 1130494775867523092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162395) (lf 7231817312605183361044) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3260753) (lf 792721502327144480) (lf 1335435)) (node (lf 31338833174565) (lf 7896026204447548293148) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490487432) (lf 8634040099078023069754) (lf 13490487432) (lf 13490487432)) (node (lf 108807456308923179341512744) (lf 1130507971886301232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046280383705464964) (lf 786443) (lf 999890383721447462) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1035927976698888232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 6125039683181291503624) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 15704342568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 8412553061706957799468) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764553) (lf 1080989263351119972) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884494345342271550) (lf 666609717644263436) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 8412670159695316156468) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130511268676403222) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 738671707447132180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 6789194542823244169252) (lf 4630814725)) (node (lf 57728186064937) (lf 8633995046589074866204) (lf 57728186064937) (lf 57728186064937)) (node (lf 8043708269824413548682) (lf 918844281589432392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726093) (lf 1130525565012131902) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 8781505964177399201848) (lf 1695903)) (node (lf 12148170915) (lf 109959619084328) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 8486484176279750525014) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 747672309632122888) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 100067638165556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276699) (lf 8412670155297269645356) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 1130494775062216712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 7969714092754625363980) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 128657491050586) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 1116991672091082804) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339076) (lf 1130525562596212762) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211569) (lf 7010591491709087449108) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926016521) (lf 3457383) (lf 90166933372964) (lf 40134926016521)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 8855464086054305038408) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833871) (lf 1130534363252768862) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 1080983766665396314) (lf 107759119417412) (lf 10805715081)) (node (lf 99517816152213) (lf 136347495694376) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 1080983764853325914) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130775) (lf 8191183105831576469512) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1026915279752134700) (lf 1564735) (lf 1564735)) (node (lf 995415378645057692) (lf 1130491476795719692) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3211535) (lf 7231952416195958210572) (lf 3211535) (lf 3211535))) (node (node (lf 55528894308389) (lf 131957099724906) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 918834387998048310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 137999715483684) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 7969732112650693017622) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 6789149501329412243482) (lf 548883)) (node (lf 10846928735012546469922) (lf 8486276978811053899804) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57729259986953) (lf 1116992771602710582) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 137999850209318) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 42333143965709) (lf 3252619) (lf 8781478932684030279718) (lf 42333143965709)) (node (lf 3288719399) (lf 94566456066088) (lf 3288719399) (lf 3288719399)) (node (lf 130856783569098) (lf 1117004865827766348) (lf 130856783569098) (lf 130856783569098)) (node (lf 7584210993) (lf 7969660047360073564168) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 810742499382820908) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 1080992560946430048) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685025441) (lf 837768493180338228) (lf 12685025441) (lf 12685025441)) (node (lf 1004422578034032798) (lf 137998641971220) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293467) (lf 6051252713483388846100) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3424597) (lf 999887085186564128) (lf 1597603)) (node (lf 26940786663433) (lf 7527109337371195686940) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829040083011) (lf 8412697184591615311930) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 138000521297968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 1138814) (lf 972874282441244714) (lf 385041)) (node (lf 11879686289) (lf 963872580610506792) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1035944469373648980) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 738665108498317320) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519248516) (lf 98967589650476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405154423445291048) (lf 8633977040986658373676) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 119311374647496) (lf 9150666050922397696102) (lf 119311374647496) (lf 119311374647496)) (node (lf 991345) (lf 6051225687487578062860) (lf 991345) (lf 991345))) (node (node (lf 12819095707) (lf 14228111444) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 981883681256456244) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 137998776467478) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 6494001592850987663380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 7010591500505180471332) (lf 13221568645)) (node (lf 89464347826474012186542088) (lf 954848891365916700) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8634058124478159274122) (lf 954873080621727816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 1130525565414785092) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 981886982677020730) (lf 8781532985775163473976) (lf 2214731789)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 1026938369496318038) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 8781397851398063046664) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 12080382004) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 963864884700430380) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 120410684874907) (lf 1130507969201946632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 8191093036038052151308) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 15435874400) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 7896044233139708969014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727093284) (lf 1130494776672829472) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3326257) (lf 828743702276407316) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188989886728839172) (lf 3441003) (lf 972867686445547556) (lf 1188989886728839172)) (node (lf 1351106279510458404) (lf 8855473069064303984668) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854107422429315212) (lf 8855473093253559795784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834702) (lf 5903588682303826657288) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1204243) (lf 136348502524000) (lf 122052770775110) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1117018059967332392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8634112174264247173210) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 855758702970912776) (lf 16577650871) (lf 16577650871))) (node (node (lf 6862900449933387776138) (lf 128655075131446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216672815) (lf 94566456492076) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 1130500272888872972) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326223) (lf 8781478918390379118604) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565667) (lf 16107159664) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 963870382258569270) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 1130507971080994852) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211583) (lf 747680008495218710) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 6125057710773940551712) (lf 1204357)) (node (lf 10847144912193109418018) (lf 8043591149838238384156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 8043699252721969889338) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 138001460477994) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7969876236634862157862) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1026919677798285352) (lf 4228243499) (lf 4228243499)) (node (lf 7583932489) (lf 1026932873683042380) (lf 7583932489) (lf 7583932489)) (node (lf 16175186156) (lf 6124994647185017716744) (lf 16175186156) (lf 16175186156))) (node (node (lf 99516339626131) (lf 11543085096) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 8412535047308448284716) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 131949851967584) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 6493920523659648335884) (lf 1941725) (lf 1941725))) (node (node (lf 103914654638221) (lf 125358016593996) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222547104) (lf 900818889976905780) (lf 104466222547104) (lf 104466222547104)) (node (lf 794719) (lf 1130488178931875862) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 720657308937617428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 7231871364596804927524) (lf 1409359877)) (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 981886981804605498) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 1130514569493037112) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 1053928084040663068) (lf 1071964470836232234) (lf 1187979)) (node (lf 131953275011216) (lf 1053944574500093992) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698586323) (lf 116556689047636) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 7969732104954111623176) (lf 2056439) (lf 2056439))) (node (node (lf 152837887811602) (lf 119858310889516) (lf 152837887811602) (lf 152837887811602)) (node (lf 16711622837) (lf 8043699245025388494892) (lf 16711622837) (lf 16711622837)) (node (lf 136354006204616) (lf 1117021358905032810) (lf 136354006204616) (lf 136354006204616)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1035926877187604532) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7969741118750436147220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 855774096133701668) (lf 11074183301)) (node (lf 58827831877675) (lf 8486484144393913319452) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 963880279876485192) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 16845176902) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 981896878281670732) (lf 8191264197013148352568) (lf 3288473609)) (node (lf 1482805) (lf 117656200593448) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 117656200675414) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 6789194527430081380360) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 131953475846196) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 9150548925446248644652) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1130522262853320712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 8191102043237306908684) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 1032288) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 8633913996089433210934) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 1130507970812559392) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473717) (lf 909808495569223700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 900799099506311300) (lf 3162479) (lf 6789194543922755797030) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1116978477951549468) (lf 97318390243469) (lf 97318390243469)) (node (lf 647239) (lf 9150666034429723279432) (lf 647239) (lf 647239)) (node (lf 110621361574202983892762670) (lf 6493884492663606050824) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5570224147) (lf 126452293746699) (lf 1071975465952804952) (lf 5570224147)) (node (lf 34638441930775) (lf 1117019159478976552) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 1053962168028708954) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 882780300735184904) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618172539877081226) (lf 116560715481146) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719070832541742) (lf 8855473077860397006892) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 105785658228184424664186958) (lf 137998105100300) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277077) (lf 8781532961585907662860) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565637) (lf 900805692213231644) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854519879) (lf 981884782781349942) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135255434215590) (lf 1103503965503078436) (lf 135255434215590) (lf 135255434215590)) (node (lf 3350935) (lf 828744801788035094) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 6051252716781923729434) (lf 155653)) (node (lf 1026919682161262724) (lf 85770363011100) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 100064014630966) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 1130500274633703462) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 221195) (lf 3482023) (lf 7010591501604692099110) (lf 221195)) (node (lf 846773498580074636) (lf 954857684640038952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731147) (lf 963882476886474828) (lf 7449731147) (lf 7449731147)) (node (lf 131957436268750) (lf 5903624711100845686792) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 131949851967528) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568621101266) (lf 1080989262411497568) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905708437688) (lf 1071931485487415304) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888187405) (lf 131953878499386) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341489) (lf 9150666019036560490540) (lf 12819341489) (lf 12819341489)) (node (lf 122610245099727) (lf 1130488178797658132) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3178833) (lf 6494001599448057430048) (lf 1335431)) (node (lf 126456052375686) (lf 6863008536317934354460) (lf 126456052375686) (lf 126456052375686)) (node (lf 57730333745161) (lf 8043744288718243676218) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 16845176874) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552966797) (lf 327691) (lf 909818391173873702) (lf 112711552966797)) (node (lf 1450033) (lf 981884780365135912) (lf 1450033) (lf 1450033)) (node (lf 12396716463577138528272) (lf 1080976069211586636) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 974931) (lf 693629114103578632) (lf 974931) (lf 974931))) (node (node (lf 117110136348821) (lf 14630469672) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 7822257251347178405932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 9150639028225121796196) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8523735103) (lf 7453151215494289850380) (lf 8523735103) (lf 8523735103))) (node (node (lf 8117414155484147122316) (lf 117661971955796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 9150503893848021368884) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1130500273559961622) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 6789140490831622602772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 57728185999397) (lf 918820092333621276) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416455883) (lf 8855491099955487916090) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498763978) (lf 138001460543550) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1695883) (lf 126450682626059) (lf 855785088968278072) (lf 1695883)) (node (lf 3959873587) (lf 1035937872303685672) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1117009264277127252) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 6789149491433807593480) (lf 2056403) (lf 2056403))) (node (node (lf 118208171532435) (lf 131952938975276) (lf 118208171532435) (lf 118208171532435)) (node (lf 1414164371814629418) (lf 918828890439909420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 1130488177992351752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 6789122472035066576908) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455658000) (lf 14630518874) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 97926681115943860034904068) (lf 1026919679543509044) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 7010555462912068419604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3539301) (lf 882795693897973796) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1053928081825988636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1117002666804510792) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 1130525566756962392) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731940489) (lf 1035947770123173978) (lf 1071957873766760504) (lf 9731940489)) (node (lf 1387137825643986964) (lf 125351037239336) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 1026940568519573594) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 7010591485112017682440) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421711769747) (lf 112162400469046) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058221) (lf 8855419034664868462636) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1130484879725854732) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 7969786150348663422988) (lf 3293453) (lf 3293453))) (node (node (lf 55528894275619) (lf 128658296356966) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 918834385984782390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 137999447556128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 6493992586751244533782) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 720660607472500762) (lf 286731)) (node (lf 30239321546787) (lf 8043555121041219354652) (lf 30239321546787) (lf 30239321546787)) (node (lf 4899528713) (lf 8855473083357955145782) (lf 4899528713) (lf 4899528713)) (node (lf 62129454243881) (lf 137999849930790) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269899) (lf 3473779) (lf 7969822193439333613606) (lf 1269899)) (node (lf 1062952877763625100) (lf 1035922479140667432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972619) (lf 1035940071327137868) (lf 14966972619) (lf 14966972619)) (node (lf 7584211049) (lf 6493920521460625080328) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161240211) (lf 119857237147676) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1080990361923141728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 1071931485487693832) (lf 2056427) (lf 2056427))) (node (node (lf 88521223397525) (lf 117661166649416) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819243169) (lf 7527091336166825705524) (lf 12819243169) (lf 12819243169)) (node (lf 122610177982622) (lf 137998641741844) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195163) (lf 693635711173345300) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3293521) (lf 828750299346173984) (lf 1597579)) (node (lf 22542605918217) (lf 819740900531290140) (lf 22542605918217) (lf 22542605918217)) (node (lf 14497161352) (lf 8855401027962940342330) (lf 14497161352) (lf 14497161352)) (node (lf 108807751456828358694338600) (lf 138000521019440) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7527046286980976582794) (lf 1138784) (lf 8781650069469870669862) (lf 7527046286980976582794)) (node (lf 91882494582086001678942224) (lf 1053942375476805672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 963886876946251860) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 720650711867850760) (lf 679987) (lf 679987))) (node (node (lf 954862087519248530) (lf 16107044904) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279136309) (lf 8633913990591875072044) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043093) (lf 1117018060370149476) (lf 136903762043093) (lf 136903762043093)) (node (lf 1040505) (lf 8781316788803793485836) (lf 1040505) (lf 1040505))) (node (node (lf 12819112095) (lf 128657088397396) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8486457135990288580660) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 137998776188950) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 7969732111551181389844) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 792723699068698660) (lf 9463472261)) (node (lf 57727649128457) (lf 918820094346887196) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 8486421118188385828936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 138001460822078) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394321723526) (lf 1080958477897957420) (lf 7453367412465659838520) (lf 927828394321723526)) (node (lf 12148170899) (lf 112158642372648) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 8634058128869695373398) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 7969741112153366380552) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 102266661453876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004373065261234) (lf 8855392013067104190508) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245066955) (lf 137997836435464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 6125057699778824273932) (lf 3416479) (lf 3416479))) (node (node (lf 88521290514576) (lf 131956025983066) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111747289283) (lf 7379535399074901999670) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 137999044902938) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244337) (lf 7231952420594004721684) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188972292932182020) (lf 3178857) (lf 7969903257133114802212) (lf 1188972292932182020)) (node (lf 26941055131661) (lf 8855464061865049227292) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 9150611991234194735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 138004682096744) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 972885278631592004) (lf 11879456905)) (node (lf 101716973625493) (lf 8456503336) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1117012562409160794) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 828737105206640648) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 12214599734) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 1035922479141093420) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1130493675819008012) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7453313345080875483148) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 136355146301546) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 954863183003811894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 1130500274499485732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 6494001593950499291158) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 747682207518474266) (lf 548899)) (node (lf 10847144907794660253730) (lf 774704906270769180) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5973286981) (lf 8043681238323460374586) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 1130534359494672422) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3449251) (lf 8191210143922015158310) (lf 42334217805837)) (node (lf 4228259887) (lf 819754091852234792) (lf 4228259887) (lf 4228259887)) (node (lf 6510207049) (lf 112158642536524) (lf 6510207049) (lf 6510207049)) (node (lf 925801) (lf 8191020976244990836744) (lf 925801) (lf 925801))) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 1117021358502264928) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230805) (lf 13422805064) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416589985) (lf 7822320306140008218676) (lf 12416589985) (lf 12416589985)) (node (lf 6510338137) (lf 1130514567077117972) (lf 6510338137) (lf 6510338137)) (node (lf 3326235) (lf 6125039689778361270292) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 7896044218846057807900) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 8486484160886587736122) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 1130534360165761072) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 774704907143184412) (lf 855785088431357994) (lf 385035)) (node (lf 16174686381) (lf 981886979388424232) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 1053958868151566420) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 6493992579054663139336) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8855337969871575646252) (lf 12416639157) (lf 12416639157)) (node (lf 136354006221012) (lf 1117019159881777254) (lf 136354006221012) (lf 136354006221012)) (node (lf 991329) (lf 6125012663782550487052) (lf 991329) (lf 991329))) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 8486484157588052852788) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 1130534358420930582) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 6789149498030877360148) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8191183121224739258404) (lf 10000375941)) (node (lf 32438747504683) (lf 963856088607408156) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 8043744296414825070664) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1130534361507938372) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 102263910301754) (lf 999900278654812216) (lf 3288473613)) (node (lf 12550824099) (lf 116556688949288) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 1035945568885276758) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 792708304429465608) (lf 2007253) (lf 2007253))) (node (node (lf 32437539397651) (lf 125356405981236) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998078618) (lf 8412679162496524402732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 1130511267736879112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 738667311682322444) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 15704342624) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 8043618185729653817398) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497681093) (lf 137999447048224) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375413) (lf 8781478922788425629716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188989886728896521) (lf 3457387) (lf 999889284209819684) (lf 1188989886728896521)) (node (lf 1351104630041640972) (lf 1035913684658733084) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097415308) (lf 9150620998433449492552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110620845065368920025317422) (lf 6051162634893771505672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 136348770959456) (lf 1071978764487606342) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 125352782102568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470535) (lf 8855473103149164445786) (lf 52232641470535) (lf 52232641470535)) (node (lf 1117028512710705334) (lf 882780298453483528) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8043492070650799079562) (lf 131953610063926) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1432179320012849198) (lf 9150611975841031946284) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825498701911) (lf 1130504670935449612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 855760901994168332) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 16644030584) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512367419458) (lf 963870384271835190) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135255904018658) (lf 1130511269615927332) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244351) (lf 792716002487304214) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 6493992592248802672672) (lf 1335429)) (node (lf 127005875298467) (lf 810733701276532764) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 918836585008037946) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 138001863180330) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 972868784883286054) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1035926877187244072) (lf 7449468971) (lf 7449468971)) (node (lf 7584096333) (lf 8855473095452583051340) (lf 7584096333) (lf 7584096333)) (node (lf 132507124990128) (lf 6493929528659879837704) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670547) (lf 12080021544) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 8855256905078282829868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 136347898544224) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941693) (lf 6789068428839538032652) (lf 1941693) (lf 1941693))) (node (node (lf 121506840682637) (lf 126457528238156) (lf 121506840682637) (lf 121506840682637)) (node (lf 104465954111648) (lf 7822338320538517733428) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338081) (lf 1130491477466808342) (lf 6510338081) (lf 6510338081)) (node (lf 3522845) (lf 7969714097152671875092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 747687702794911780) (lf 2483101701)) (node (lf 31339370061861) (lf 900805693824106524) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291179273090748661770) (lf 102263037886522) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 1130525564609478712) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187975) (lf 94567060045864) (lf 828759095439196208) (lf 1187975)) (node (lf 1466419) (lf 1080966172666970152) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1026937271729553492) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 8191093033839028895752) (lf 2023651) (lf 2023651))) (node (node (lf 1252047979033059346) (lf 11543511084) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 136351858475188) (lf 918828888426643500) (lf 136351858475188) (lf 136351858475188)) (node (lf 1794139) (lf 1117024657439916144) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 693631313126834188) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 128657222615126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 1053941275965521972) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 137999044395034) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 8191102047635353419796) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 882795691616272420) (lf 13221666949)) (node (lf 58827831894059) (lf 8634058096983858167836) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167947789) (lf 981894676372734024) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929895) (lf 138004682096710) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139273) (lf 116557293273172) (lf 909828286778523704) (lf 139273)) (node (lf 31339638464533) (lf 119853210615848) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 1026938371241181270) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 7010555456314998652936) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224881745549475850) (lf 136351522422836) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107357) (lf 963864886713696300) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1130525561388253192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 747674510937079820) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8855274924974350483510) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 1130511269347491872) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506485) (lf 8191327227616722354196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 109960357789828) (lf 3244399) (lf 7010555472807673069606) (lf 109960357789828)) (node (lf 130304007577765) (lf 810742494416699432) (lf 130304007577765) (lf 130304007577765)) (node (lf 778319) (lf 1080973870188331080) (lf 778319) (lf 778319)) (node (lf 132507192090855) (lf 7010393326728413020168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 136348502573176) (lf 1071978764487688286) (lf 10134659219)) (node (lf 31339772698647) (lf 126452293746728) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 1080983765792981082) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 909801896486158344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1286173) (lf 119859250413626) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 1035922480751755308) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520526) (lf 1130514566540247052) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326229) (lf 76972793839628) (lf 3326229) (lf 3326229))) (node (node (lf 125906229436549) (lf 963856087935942684) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 1026920777310273590) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135255904018598) (lf 1130525563267301412) (lf 135255904018598) (lf 135255904018598)) (node (lf 3547567) (lf 8781478923887937257494) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 6125039693076896153626) (lf 286725)) (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 1103483074916057126) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 352267) (lf 3359091) (lf 7231952430489609371686) (lf 352267)) (node (lf 1062952877965025444) (lf 963864884028997672) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989319) (lf 963882478899740748) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 6051198663690790535176) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 136347898544168) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917878962176150) (lf 1117018059967332448) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1121531563521802424) (lf 8191327221019652587528) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305635340) (lf 12483280954) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819341473) (lf 1080958477025542188) (lf 12819341473) (lf 12819341473)) (node (lf 122610245099679) (lf 1130491477332590612) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 6493947549655459119124) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3211601) (lf 6789149504627947126816) (lf 1597575)) (node (lf 1035927981061849222) (lf 7527091322972686172188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 963872581281824826) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 138004682096682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6346382602072256233604) (lf 13422911560) (lf 8191327237512327004198) (lf 6346382602072256233604)) (node (lf 26941189365801) (lf 100062001020968) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473472877428752) (lf 1117004866230616140) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 974899) (lf 693629116385280008) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 786472) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8043618180232095678508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 1053967665586847844) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523604031) (lf 7969660049559096819724) (lf 8523604031) (lf 8523604031))) (node (node (lf 8117414157133615890572) (lf 14227865684) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 918833288486420532) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130504671606538262) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 7010501419716539875348) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 90164651442212) (lf 2483200005)) (node (lf 57727112224777) (lf 8412634117704157593628) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314784459) (lf 1053944575842664506) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177963) (lf 1130514569895690302) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302663) (lf 837764098019508268) (lf 8191210153817619808312) (lf 1302663)) (node (lf 12282405043) (lf 1080973869248479272) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 981902372954128470) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 7010510420318724866056) (lf 2056371) (lf 2056371))) (node (node (lf 118209782210711) (lf 136350985551916) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814629402) (lf 7896161321232462676012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350219) (lf 1130491476527284232) (lf 122610379350219) (lf 122610379350219)) (node (lf 3285391) (lf 7231844329804901122060) (lf 3285391) (lf 3285391))) (node (node (lf 158336117121040) (lf 125358956118106) (lf 158336117121040) (lf 158336117121040)) (node (lf 112713432342723) (lf 8634112153373526245428) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139264581) (lf 137999044624410) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457325) (lf 7969786154746709934100) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3408231) (lf 8781532974780047196196) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1116978477548699676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 109959619280968) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897071) (lf 1130534362850115672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715085) (lf 1035947770391609434) (lf 104460584534078) (lf 10805715085)) (node (lf 1387139475112755220) (lf 126450683084840) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9002984002601856041108) (lf 1035947767908532314) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 7231952413996934955016) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 116560447045686) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 9150566939844758159404) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1130485979237498892) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 792710507210866700) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 131956831289446) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 8855355989767643299894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 1130534359092019232) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178809) (lf 6789140491931134230550) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 7969714100451206758426) (lf 548875)) (node (lf 30239724216359) (lf 774704904257503260) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 1035927978309894198) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 3506547) (lf 8191183122324250886182) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1053936877918584872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1053954470105055308) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 7010429355525432049672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 10469769244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 810742497369554988) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1117019159478976608) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411))) (node (node (lf 88521223397517) (lf 13422559304) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685090993) (lf 819754094670823476) (lf 12685090993) (lf 12685090993)) (node (lf 122610177917086) (lf 1130500273425743892) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244315) (lf 7969687075554907602964) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3342673) (lf 87967910117408) (lf 1335443)) (node (lf 57727112241189) (lf 9150404801462079504412) (lf 57727112241189) (lf 57727112241189)) (node (lf 118760746287240) (lf 963872583295090746) (lf 118760746287240) (lf 118760746287240)) (node (lf 108807751488355205487591464) (lf 1130514568956166192) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7527046286980775231620) (lf 1106046) (lf 1071947978162110502) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 100064014286888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 981901273442500692) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 720650714149552136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087049461892) (lf 16643981352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136297) (lf 900814489917128748) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043081) (lf 8855491124144743727206) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040497) (lf 6124994649384040972300) (lf 1040497) (lf 1040497))) (node (node (lf 14966595743) (lf 131955623329876) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 954862085505450036) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 1130514567211335702) (lf 6913024035) (lf 6913024035)) (node (lf 3227943) (lf 8191093040436098662420) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 7969786163542802956324) (lf 10000343173)) (node (lf 57728185999369) (lf 954848889352650780) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478226456714) (lf 918844283602698312) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177957) (lf 1130534361105285182) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 8191237175415384080440) (lf 1187857)) (node (lf 12550856883) (lf 963886874261880872) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 8855419057754612645974) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 8191102041038283653128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386419851398) (lf 109963242962996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150620029082) (lf 954857687458938924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 1130500272620437512) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 738667309400621068) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 14630764634) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 7527109351664846848054) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 1130534358689366042) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260721) (lf 828743699994705940) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188989885118226436) (lf 3309929) (lf 8191264186018032074788) (lf 1188989885118226436)) (node (lf 24741897609229) (lf 1026906485403975708) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 1026930674659786824) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324271) (lf 5460866824533992112136) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879587985) (lf 119856096591962) (lf 999906876395864132) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1035953265466703912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 119855223930970) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 8781478916191355863048) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 1053936877919010860) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1130494775330652172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8191183108030599725068) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414891845003001860) (lf 15704506474) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167501956) (lf 954863185017077814) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 1103483074781839396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 6789149499130388987926) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 9518817198302440800260) (lf 3260747) (lf 828747000811290650) (lf 9518817198302440800260)) (node (lf 10847144912192706764834) (lf 6715425576528734748700) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7047028805) (lf 8486403096093294919738) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 138000520839210) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 855775195645329446) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 900818886352863272) (lf 7449485359) (lf 7449485359)) (node (lf 7583948873) (lf 8855464088253328293964) (lf 7583948873) (lf 7583948873)) (node (lf 7584161841) (lf 666607518621007880) (lf 7584161841) (lf 7584161841))) (node (node (lf 10182981046450943836164) (lf 136349911810076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 7896026213243641315372) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 128651317035104) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381))) (node (node (lf 88521223348365) (lf 117661435084876) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466222612656) (lf 900818887963639860) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510338137) (lf 1130525562193559572) (lf 6510338137) (lf 6510338137)) (node (lf 3375389) (lf 6789122476433113088020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490133) (lf 6789149506826970382372) (lf 1089541)) (node (lf 31338833174537) (lf 8043618171436002656284) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979639883) (lf 8634058113476532584506) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 1130507972423172152) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 837755301926486044) (lf 101162049536042) (lf 647215)) (node (lf 132503030833297) (lf 102261024309288) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1080980466318442580) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 6789140484234552836104) (lf 2007251) (lf 2007251))) (node (node (lf 47832446984211) (lf 102266124582956) (lf 47832446984211) (lf 47832446984211)) (node (lf 136901614297269) (lf 9150485875051465343020) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117012018962530504) (lf 9150666053121420951658) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 925793) (lf 693631311247785996) (lf 925793) (lf 925793))) (node (node (lf 12819095703) (lf 14362083414) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 8634058110177997701172) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 1130491477735243802) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 7231871355800711905300) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 828752498369429540) (lf 11074117765)) (node (lf 58827026571307) (lf 8855401011470265925660) (lf 58827026571307) (lf 58827026571307)) (node (lf 5167996997) (lf 963880277863219272) (lf 5167996997) (lf 5167996997)) (node (lf 15906676909) (lf 138002265882694) (lf 15906676909) (lf 15906676909))) (node (node (lf 139277) (lf 1035930177937129530) (lf 101162049650744) (lf 139277)) (node (lf 12550824083) (lf 981902372551442472) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 1080981565830070358) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007221) (lf 74771488653320) (lf 2007221) (lf 2007221))) (node (node (lf 50029725442067) (lf 126455917625396) (lf 50029725442067) (lf 50029725442067)) (node (lf 1548475) (lf 8486466138791496826924) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675162) (lf 137997836664840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 8781388846397831544844) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 16107044960) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 837769592691966006) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 1130500274231050272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391797) (lf 8191210134026410508308) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79174032212100) (lf 3506539) (lf 1071946878650482724) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 8855491083462813499420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 1035937873914544200) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 6124949611188743929864) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 9060728928) (lf 130849266532422) (lf 1812111379)) (node (lf 1499191) (lf 1053968763756265512) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 1035947769519194202) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 12214845494) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1432213954964701230) (lf 1026915281496997932) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825364451415) (lf 1130507969470382092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 8191237151226128269324) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 774704900767809564) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106405347394) (lf 981884780768084022) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1108016365720846502) (lf 137999715713060) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277119) (lf 8191147084731138834454) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 7969732118148251156512) (lf 1597573)) (node (lf 100066766635142) (lf 8412526031313100505116) (lf 100066766635142) (lf 100066766635142)) (node (lf 7047159881) (lf 918836587021303866) (lf 7047159881) (lf 7047159881)) (node (lf 57731139051561) (lf 16844898346) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 999890383050162214) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 1116991671687872552) (lf 4228243495) (lf 4228243495)) (node (lf 7584096329) (lf 9150621000632472748108) (lf 7584096329) (lf 7584096329)) (node (lf 132507124990128) (lf 675614715594063880) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117110136283283) (lf 12482723880) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 8855473108646722584676) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 7010429357724455305228) (lf 1810621) (lf 1810621))) (node (node (lf 6936696433977169445004) (lf 131955086458956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103366442483872) (lf 918833286473154612) (lf 103366442483872) (lf 103366442483872)) (node (lf 794713) (lf 1130493676490096662) (lf 794713) (lf 794713)) (node (lf 3178785) (lf 6125057704176870785044) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 26940786647049) (lf 8486403079600620503068) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385855918090) (lf 8634112156672061128762) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 138001058168888) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 94560953106443) (lf 855780693203468336) (lf 1302673)) (node (lf 3691421747) (lf 102263037575208) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1035944470984310868) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 738665112659066888) (lf 2023635) (lf 2023635))) (node (node (lf 152837888065559) (lf 125355869110316) (lf 152837888065559) (lf 152837888065559)) (node (lf 1531963) (lf 8486421102795223040044) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 7969687071156861091852) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1116991671688233012) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 1130500273828397082) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 747678908983590932) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 7453367401470543560740) (lf 13221798021)) (node (lf 58827831861283) (lf 981870489130188828) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495237412451287052) (lf 981894678385999944) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 1130525565817438282) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 981902375571374166) (lf 972878681561825336) (lf 3288604689)) (node (lf 1387139475112869924) (lf 1053962166686400552) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 1035945570495938646) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 792708305905909768) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368996933625331722) (lf 12080627764) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548469) (lf 981879283209945132) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 137997836943368) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 76970511908876) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 128658162139236) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 837769594705231926) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 137999447277600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 972858890352525332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 109960827576454) (lf 3285391) (lf 792724798580326438) (lf 109960827576454)) (node (lf 130304007577741) (lf 819749693805658152) (lf 130304007577741) (lf 130304007577741)) (node (lf 909391) (lf 1117002667207360584) (lf 909391) (lf 909391)) (node (lf 132507192090831) (lf 630578719320277000) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 136348771008632) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1080992560946429992) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1117012562812010586) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543862660726840) (lf 972852292208869384) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143888236565) (lf 12483035194) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 8855491092258906521644) (lf 12819325087) (lf 12819325087)) (node (lf 12913288357932669026382) (lf 1130525561656688652) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162391) (lf 972854492306014220) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 981870486713860124) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 1035927976699232310) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 137999715991588) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178821) (lf 8191210135125922136086) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 6789122479731647971354) (lf 548869)) (node (lf 1026919682631049348) (lf 6862963500321660567580) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5973286983) (lf 8855464076158700388406) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 1130504672680280102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 614411) (lf 3391859) (lf 828753595599355942) (lf 614411)) (node (lf 1062946280693858444) (lf 981879282806915112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 981896875395989580) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877774) (lf 6124985639985762959368) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 6715425585324827770924) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270019068054) (lf 125352782102624) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121531563521802424) (lf 972852293282758664) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279038238836817932) (lf 112163608428616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819308721) (lf 1116987274044571692) (lf 12819308721) (lf 12819308721)) (node (lf 122610177982670) (lf 1130493676355878932) (lf 122610177982670) (lf 122610177982670)) (node (lf 3326231) (lf 6789095454835348815892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3244369) (lf 747685506053357600) (lf 1204363)) (node (lf 26940786663461) (lf 7822239228152575868956) (lf 26940786663461) (lf 26940786663461)) (node (lf 14497161412) (lf 8412679170193105797178) (lf 14497161412) (lf 14497161412)) (node (lf 108807751488355205487820872) (lf 1130504673351368752) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7526974222789667537028) (lf 1106016) (lf 972868785957175334) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 1026920777309929512) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473472877395984) (lf 963886874932985940) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 811091) (lf 6051252706886319079432) (lf 811091) (lf 811091))) (node (node (lf 810733704834072708) (lf 15301640232) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 837764095133827116) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987481672) (lf 9150666049822886068324) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826438225983) (lf 8191020978444014092300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 954862083492184116) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 7231862348601457147924) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 972867685371428900) (lf 4630683653)) (node (lf 31339370061833) (lf 8486421093999130017820) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314800843) (lf 1080966173606936634) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 1130522266477199422) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 981879286095626284) (lf 855785091249979448) (lf 1695879)) (node (lf 12550840499) (lf 1117002666804314152) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 8412697199984778100822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 7231871349203642138632) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 11543756844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 954857685445673004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733439179) (lf 1130493675550572552) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 720652910891106316) (lf 3318163) (lf 3318163))) (node (node (lf 10805829789) (lf 126458467762266) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853827) (lf 1053941277307781172) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1130514567479771162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 792714905257377812) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134925950981) (lf 3424615) (lf 972867685371658276) (lf 40134925950981)) (node (lf 1417261) (lf 85770363469852) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 8486529204579442917448) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324327) (lf 138003608305758) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 1053962168901124186) (lf 972885277557702724) (lf 11879456909)) (node (lf 101716973740197) (lf 128649974775848) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1053962166686449754) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 828737102924939272) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 117659958689846) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 981879285223211052) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1130488178260787212) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7010591487311040937996) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 15436071014) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 9150503894947532996662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1130494776941264932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 7010501420816051503126) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 7969732114849716273178) (lf 286739)) (node (lf 56628540153895) (lf 8412490002516081475612) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 1053942376819408950) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 1130525563401519142) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3539315) (lf 828753597881057318) (lf 1155085)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1080976068271931468) (lf 16040845519) (lf 16040845519)) (node (lf 925807) (lf 666607516339306504) (lf 925807) (lf 925807))) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 9150395803058917769260) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 126452293746784) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 121506840682651) (lf 131954818023496) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685090977) (lf 8412535051706494795828) (lf 12685090977) (lf 12685090977)) (node (lf 122609909481630) (lf 1130507970007253012) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277083) (lf 693635713455046676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3375445) (lf 972865487422292000) (lf 1597587)) (node (lf 31339370061863) (lf 819740902544556060) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 981886979791339578) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130525564072607792) (lf 1925227) (lf 1925227))) (node (node (lf 139275) (lf 1032203) (lf 96761721258026) (lf 139275)) (node (lf 11216124826914795094032) (lf 900822184887795752) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933395) (lf 1026937269984690260) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 6125057697579801018376) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 1032232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 8486403088396713525292) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762026697) (lf 9150639029324633423974) (lf 136903762026697) (lf 136903762026697)) (node (lf 1040481) (lf 6789077436038792790028) (lf 1040481) (lf 1040481))) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 963869282746941492) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 1130525562327777302) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 738671709728833556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3244383) (lf 792723701350400036) (lf 11074084997)) (node (lf 89464347826477860678582308) (lf 8855392004271011168284) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8634058123378647646346) (lf 954873078608461896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177933) (lf 138001863196740) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 918836587893719098) (lf 882806689014251576) (lf 1140957193)) (node (lf 12282388643) (lf 116554675683368) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 981902374967394390) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 747672311913824264) (lf 2040053) (lf 2040053))) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004373065261210) (lf 8043744281021662281772) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 1130504670667014152) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7969732107153134878732) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 15301640288) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 7822257256844736544822) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 1130493677161185312) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309873) (lf 8191183112428646236180) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152083120300036) (lf 3359083) (lf 8191327236412815376420) (lf 9740205152083120300036)) (node (lf 26941055082509) (lf 8634112140179386712092) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 8634112164368642523208) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291535) (lf 5682227753418909384712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 792721505079361672) (lf 126450683084811) (lf 118754235842630) (lf 792721505079361672)) (node (lf 9002857885867424759956) (lf 1080989262411497512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1026940570264436826) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 855758700689211400) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705583) (lf 1116987273641721900) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 137998104870924) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 828739304229896204) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499043) (lf 136355548954736) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 1130504672546062372) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522875) (lf 8191102048734865047574) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 84669375234074) (lf 1138821)) (node (lf 10847144912193109426215) (lf 7527082315773431414812) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4899512329) (lf 7896125300132025040954) (lf 4899512329) (lf 4899512329)) (node (lf 62129454227497) (lf 138001057775658) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 882796791127900198) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 98962489376808) (lf 3154468903) (lf 3154468903)) (node (lf 6510190665) (lf 9150611993433217990732) (lf 6510190665) (lf 6510190665)) (node (lf 132507192107185) (lf 6051207670890045292552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645083369476) (lf 10470015004) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 819749696624312364) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 1117024657037197408) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 666609713483513868) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682645) (lf 13690994764) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466222612640) (lf 8633977045384704884788) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018337) (lf 1130534358286712852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440925) (lf 7231844334202947633172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3539285) (lf 7010510435711887654948) (lf 872488965)) (node (lf 57728185999399) (lf 837755299040804892) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979607107) (lf 8855419042361449857082) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 138001057890360) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1216014783430656010) (lf 981870490002604060) (lf 1071957873766367274) (lf 1216014783430656010)) (node (lf 16174686353) (lf 1035930175722176552) (lf 16174686353) (lf 16174686353)) (node (lf 14430150867) (lf 1117009263874277460) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 738665110377365512) (lf 2007219) (lf 2007219))) (node (node (lf 152835740327954) (lf 116559775957036) (lf 152835740327954) (lf 152835740327954)) (node (lf 16711622839) (lf 900814491930394668) (lf 16711622839) (lf 16711622839)) (node (lf 136354006221000) (lf 1080992561886003306) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162371) (lf 6789095450437302304780) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1026919677798645812) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 1130493676758532122) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 747678906701889556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969849213937586257956) (lf 13221601413)) (node (lf 58826892337187) (lf 963856090620674076) (lf 58826892337187) (lf 58826892337187)) (node (lf 5167996941) (lf 9150548940839411433544) (lf 5167996941) (lf 5167996941)) (node (lf 15906480301) (lf 138003608223814) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 102263910547514) (lf 1071957873766481976) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 117654187327528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 1117010363385905238) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 74773770354696) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 128654940913716) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 8634040091381441675308) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1130514566271811592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 6789149493632830849036) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 16643981408) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 8486340043499488362550) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 1130504672277626912) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424565) (lf 855765300040679444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900799099506311300) (lf 3539307) (lf 828753594659717158) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1053928083168247836) (lf 103915728511141) (lf 103915728511141)) (node (lf 647243) (lf 1053952272424058952) (lf 647243) (lf 647243)) (node (lf 110621361578709332299202606) (lf 630578717441228808) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 9329164384) (lf 999917871512141912) (lf 1812127763)) (node (lf 34638441930791) (lf 1080990361923141672) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 8855491117547673960538) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 8191237149027105013768) (lf 8121032793) (lf 8121032793))) (node (node (lf 8043618171440365453450) (lf 112162668904506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1432213954964668462) (lf 8634112148975479734316) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 69825364451407) (lf 1130511268005314572) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 882782499758440460) (lf 3227925) (lf 3227925))) (node (node (lf 125906229502117) (lf 810733698323644444) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 8634058111277509328950) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130857387704486) (lf 1130514568150859812) (lf 130857387704486) (lf 130857387704486)) (node (lf 3309887) (lf 8191183113528157863958) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 8191093047033168429088) (lf 1138823)) (node (lf 126455045701766) (lf 8486313007608072929308) (lf 126455045701766) (lf 126455045701766)) (node (lf 5973286921) (lf 7896161328929044070458) (lf 5973286921) (lf 5973286921)) (node (lf 66528037642313) (lf 138002265882666) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 3539327) (lf 91266445000742) (lf 112711552868493)) (node (lf 7449468967) (lf 98964502642728) (lf 7449468967) (lf 7449468967)) (node (lf 6510157841) (lf 1035940072937799756) (lf 6510157841) (lf 6510157841)) (node (lf 16175186096) (lf 675614717875765256) (lf 16175186096) (lf 16175186096))) (node (node (lf 99516339626117) (lf 13422362664) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 819749698637578284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 9150621013826612281444) (lf 66526426865737) (lf 66526426865737)) (node (lf 1126034063100707004) (lf 7231790286609372577804) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 8117414157133615939732) (lf 136353133035596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 8412634130898297126964) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 1130494776001740822) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 738671705568083988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3227993) (lf 8191102056431446442020) (lf 1409392645)) (node (lf 57727649128485) (lf 9150485866255372320796) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385788735498) (lf 8855473085556978401338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764565946594) (lf 1130534360702631992) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1695889) (lf 94567328481320) (lf 999895880608301104) (lf 1695889)) (node (lf 3959857203) (lf 109957605818408) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 1053958869493825620) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 8781388844198808289288) (lf 2023603) (lf 2023603))) (node (node (lf 1252047979033059346) (lf 126455380754476) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 34638576115755) (lf 8855355984270085161004) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224275530) (lf 1130484879457419272) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 6051252709085342334988) (lf 3227907) (lf 3227907))) (node (node (lf 158331889221648) (lf 136353804124246) (lf 158331889221648) (lf 158331889221648)) (node (lf 97926090784102505085681668) (lf 98964503003188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442787) (lf 1130504671874973722) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 792714901499232276) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3457381) (lf 7969876235535350530084) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1026906483659112476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 1026930672914923592) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929871) (lf 138002266128458) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 270353) (lf 117654187327499) (lf 999900279326097464) (lf 270353)) (node (lf 1387139475112869908) (lf 1080983764853276712) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 1080981566769725526) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 7969786148149640167432) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404369013426366930954) (lf 102266795671606) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548461) (lf 8486484153190006341676) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 1130534357481406472) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 972854491231895564) (lf 3244301) (lf 3244301))) (node (node (lf 1017911383462019235) (lf 131956697071716) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125907840311429) (lf 900819987475267638) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 1130514567882424352) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359031) (lf 999880488116797460) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109960827576452) (lf 3309935) (lf 7969786164642314584102) (lf 109960827576452)) (node (lf 103915460010125) (lf 837764092583575592) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 954875277631717452) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 630578721601978376) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 128651317035048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631447) (lf 1035953265466703968) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775325369) (lf 999873890375745544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 126456320278586) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192414) (lf 9150638997438796218412) (lf 105015844192414) (lf 105015844192414)) (node (lf 12913288357932668993614) (lf 1130534357749841932) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211543) (lf 6051207677487115059220) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682631049378) (lf 85768349745180) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4899528773) (lf 1053942375477149750) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 1130534359360454692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 855766399552307222) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p40718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df439c879d2326471e0bd91c51b9a460c0bf80e71afd4716387870d2387022c0ba5183a30605fc0448d7ea37b1c3c1bf51bb8d8a1ae4030806306422d8a8d9ce252366007c010805f017603148c48d5f071237341c38de5230646f471951b3871246cc1c38e32a367389410382691bfe09ac6bf805501120a3c387870d1bca46ec6af91bd02f6029405e8b4102ea0bd418483071b9a36cc70980f703a646ca8dec0dd051e02148de81b9036a06c47348db31b9a2dfc8e0c0f7016e46fe3b387690ed61ce439e87410f3a1e2c3c081c102ba15b409c51bd851e0214387837f060e125470951bb80aa46e60718074a36f06c48c451b581f6051a24ac23101ba06fc3ce87a10f461ce43a087450ece1d4c3e680b700e6125415751b3846204dc10891b18f0621f43d751af81b246b609b806b234f1df45a7c8970e9d23263cf825d91321dd2103c70f04ba2d3c103833306fd081e5a783871c66097410388c90e1e07fc6ff82271c260c1c1bf4b4f840e232471f8b4f03fe37fc1218e6a969f38fc10388c90e2a1b1435882ed05de016410081d51c2608bc11a8d5f22aa38ca12ecb4f04ba469a8d5c04f00e92d3e38686c30d7206e40da8e691b66396c28584f7169d46a644e8884a34f1b0c35c81b9036a39a46d98e5b0a1613dc5ad518f81e203dc8c751a38f0a074c8c3c211150b1d1c3d8425d8d861ae40dc81b51cd215d42b7850b16a1081e38686c30d722a44543825d040e06e473485750a162a1245dc04b00e9081e8c3825d1b661c2c546870f14fe22fc712825b11921c5438686c50d6222ec71f820706fe0bd48d18179003200b407e82011b2e0bbc6ff82db14f5468e6f2817b1b9a03dc09b877d0e721e748c9c0df037d461e45f870f14fe1c3454389f502ea461a45dc70b151a1c3c53f8e2504b622f41c483871bca38cc06e919b08ea464a12ec70b151a1c3c53f88bf1c4a096c12e88bb117a1c3454387150e2606d48ce8dcd02ae468c4fa8de50342067c07d91a7073a0c240a351a7836a1c3c073837f01960bd418a84751c26084406f91a58f6202dc3a3876ea33b1c3c386919ca34738943878a7f0e162a3412d8206a3431c342c64207917a0e2c8ca8e3283ff07fc00d8206a33f109403d4b3583a60842464c8c916c62cd28cec10302f1466e1549199816e1f1c8cbc8970ecd465607082a90f8e1ce43b380b708f2396a8c9c70d01ba0aa43e387390ece02dc5bf858d1cd1463606f80b6a30705ec0be817f1b2e35fc5c1c05301492dfe2428e5a96c71c3c062837e96ab2a3c3958a90966b23245a08b551abe246459a8e3f070e38cc118823d1c262d7e4668dfe96ab232c03a4b418e1e2cf605e837e966b090411a8dff1c262cce03188cd83aa087203dc05f00f5232638886c10d622d544648d5f00be232c03d84250bad232646486b90d6239ac38183071c2608e448c48cb8e221b04358804f00a21772464c7110d821ac42eb88cd166a232434c88ca919339ac35887110d82175c35c86070be62322465c70d0e162ccc4658b7d16c60f4c1e49183167d2326386870b165e23245bb8b5f07a60f248c18b3c966b39ac3128918919b1b0435887110bb2175c02e88cd166a39ac388869908422e0c6af8695223238ca466c8cd0e1a2d943858b7f07a60f245a04b558d721ac47328b55231a1c04735841d1669464600e803103f9463e8c48dcca31b1c44386870b0d821ae435885d70e020f4c1e48b7f16ca23345a0cb412307113c2198e6096ab39945aa83092305462e0748074a3131c3c3869185811605e25aad1851cca1b0c36086b91b6639ac2fa850716aa13c472d4b5596aa183c542518782ae37328c2ce65060e460e71f86fb1cd5460636086b90be945fe36983d10ac613828bad1750fcd07760ed81dd0d9945f6367852f0e011f5644d87d4a2f71b841f784f8a2f31bac36783370e0945de0ec80328fbf22743ef5175913a1f4a444c4ad09a1210e44486ac9063224c4184795908622743ca51738d9e1c0a3a6c74d108614fa8b8c059040145be36786e70e060e1c34f47ed8a820d1442488570fd945b6417916b913a210a8b4c6cf0e01459e35688451126222241cc89d10710d3e387834ea2cb2da43978b748faf224c3eb5163856e032a8b0c4b10a81457e36086b3221545761b0871e896b12b425a83bf002a1ff444b8736a2b71b442eb871909c1456625584cea2af075c8a4515580be03ac03a515381f6049a8a8d14308123bf28a7c127005a080a8a6c2ab22971ea444b87c686a31c3c1ac8350a2931c3c1a8514786be1c7a8a2c0bf0192072a8a1c41d080e3c028a0c05f01d201da89fc007000611e420384f107e604e489ec80b227721f43c1513986ae0b1c1765137835a163289ac0c3018e00ca0ecc1d703b21b32899c6e90b0d44c61758126a25f1a64896c48f019544ae0d685888e0f1b9c383512981d206a40e5512781d2449602f8074a24703a4890c05f223f109403b511d912e212a88dc0fb02511c263678708a233017c0758078a22f128488ac8050a13225c41145058a121af428251139aae14f46ad458b835a072a2c3c58b0192161a888c1fb03e600ca887c56706ce1c7a886c6c30d6a442e1b091098ace1c7a42dc89b10b5441e2198542a20b042c0b951038d8e1af410e85f8a20312ec25e8032a1ff15b487ec4b10a7d) (ReplayFast.packedGroup 6 0x22414280f90e1a1c2c00d802d006246dc3a291cd017a03240dc81ab01520294228845302f6081c0da8252840f00b48db81cd00361c54388828500c6021414d8ab9040e47a46de8e2f1c5a03dc244853d0c6210f440a815ca3d721f43c751e9847a09a48ea80751aad475614d80850e1a1c2c241863116c209843dc873d0ed202dc06e8db50a7a3782103cdeb1b6e373c6fd8df701ee037410351cd80c61c3c1bf83071cca01d48cad1951bd637bc1238d46a32b46546a682411c4d465611e823b1a9d2ae638a8711050a1c3c55c837f060e0c546d28da30476367255cc02d236e00c4386870b019206e40da84511b4636746cc8dad1b5e09a4318853d16c1094e1298da08e8b006c38a871101120a1407c86c50d621d14183821b05da1d2c55c8aab1bd2385c73280a5073a06546c582db1235399638a80e507392ae6388870b15ea2bfc330869d15f92ade6f98d47080a37d2555c70f04b22af43338ab68e971c2c5468a910cce2a2a3a2c02d236e00c400d87150e22022414282090e1e1c34385836916820dfc05280c9037206d40d5817b08a20e7419387451b4636846cd8daf1b3a0a54042874a8fdb09a48cd47458e2a1c44142870b04a61fa4318874515551fa614d80851c5a37dc6ef8e5d0e9709a406e848923351d16387870d0e1618c45468ab915ba2bfc16186df05fe1f843a587e9068a14f46fd82691c5d094e6e98e151b76388470f80dd052a020c07b82078912473207cc7150e22081c8ca828523ce018c8ea8089040e1c3c386870b23d203e41bf82b3019206e40d8821d1cd2373401884511cc214f456f872d15c103e68f3838b1bca0e1c18a8db305ea1fb409b877d0e721e7406f91eb1b9a47541b48253232a018c71291e901f2394c02b87830e8a202c36287150d620bb438681c5037e167c2cd817b02fa39947348d9709ba06e42c68587091604bc23a84eb1cb6398401683a5043e47b62f083faa3d706c48e28e3f82f606fa3f6c0f101ee46dc6e640f99bca037c71f8db30d8a1c5435882ed1bfe0124042870f0e1a1c2c48d8929123a248c15f82db04b6365c02980751abe01ac3a787390ece1df405b813716fe03e407b87eca3d346548f383871c7e018c6ff91d504a6090445d8d5ea3cf46546ff91d504a6384c8f3822b23d1479e8ca8dff1c26073c8ea808904a61c3c8f38e331c4a021414b91eb23da0dfc17a838704221eb444891bb0ed6032c23a80b6a3db389414b8085037206d47348db316fe02dc3b587410f5a2cd417d83871c7d47ae8ea91e71c660e2c6f2825301ae47a66af804b2249479e8ca82070e2a1c441518284a3c30a448cd51db843a0bd409b5195a3aa081c13c8e331c4a476c1339194969f2d3c3d45195851e02148ca51dba3aa081c13c8e3300aa094c8f08e130462476a8f0d1d5040e09e4719806303aa08741838e3f048e47846af51e5831a47128f1c03900d547868ea805500be094c03a51df912e1ea28edd1251abd47568ea80c123b547566bf8207237e0e2c6f280d101021c543898e2523aa476c06281b9036a06c47348db31b9a06840bf80f716fe1c2c8c980b7052e384c10e82f5026e1df43bf87390e7a1e743c581c102ba056c2b7825b14ed476e10391bf071637946bf826723b605ec0bf91c51b99476e0688081037e1e7c39e875d012a00d401b91551abd475638a8711040e0a2c7128d7f237e0e2c6f280d10102094c011802d03aa46dc7098dcd052e05fc8e48d7f040e46fc1c58de5005a46dc6e6817f1c4a1c54388828b03aa384c14b803101a20204386870b019206e40da84511cd236cc7308b7f01ee473629e91cca38f22643c551bf8e2a1c441444253840e1c5438882b10512081c1588e33168202fc05c82670e2a1c34385809f01ca038c226839d1abe398418380871c260a441189194840f38941038253071638cc1358d7f01ca3894129838b1c66081c1358d7f011209a46ff8055014a06346e6817b040e3894129838b1c6609ac6bf808904d237fc02a80a5032a365c054828f0356021407a91c723aa36cc8df81370efe1e0439e87410f161dac0ae80b723b6477623b8e60a3ab471c1038e2504a60e2c719826b1afe02241348dff00aa02940548453051e06ac04291d523b6398429e8e6923ba13ac27e8e651cb611dc1d2840707e6201439c882309461a5473551dd8e1a161a8edc4530e1a118c72d8e5307420ffc8eb91cf1cd1476644b8804a3af11e405b87670ed61ce43a08823101212842b683f2a3ab38cc1358d7f032a365c07a828f010a396c23c91cca3a71e2c8e8c8990ed1473e245858ca39b05743c5873d23971da405b51c784a60e2c0708e32a37f094c0d5870f231f0bd41bf4253840e38946f2918f017a06e40da81b11cd236cc6e68b7f2306037c12948158f1e21f440a425381ee0214387870d0e16464c05b825304aa31140ad8c350f1215bc39c91b38f3a07028c9c0f7237d463e6f291b30e2a463c8e3839ca30f461c3b7518f9c4a46cc8de918f062a384c14b81d305ea379471f8715232603341ce81bf01d61e746af8739046a1ea410851939c4a081c45a91b3237a463c18a8e13052e37948dd80852326472245ac7150e261c3c38580890116068445c8259116947260658475037e02dc8cb879ca327037c6f2518fa36646f417a8de50e2a36cc1ce918f026e)) (q (ReplayFast.packedGroup 6 0x11cc227926324c21fa293ec1b90b19228e07c847d01f249c446188a301ba352c0428aab125308cc6ae48a384621c2c451927d125e19ac494527d8462037414a870b016e1d9c3b587390e821d3c3d6806b125e24a4002866704252aae14a80b70ed61d043d687670e721f1c385921f23c217845559292918749c407c8295040e1c2c36086b924fa0e2492d8d45046217f46ee84870bd2230c57a8afb0cba374c5559224a5272bfc33082aea523074c2f48218a51f2cd410b85e91c394a3605b928ba3fe2cd2944c8910f594a1e09b8da0a50b03640698d3ca4c349846fb52838d821ae42fa874aa503089c1188d46a4ff09bc1358de8a4fb0e2402f829524fa01d40718d69010247dc1358dd2a4fb1c5438980190096013c02691b7237e35a40d08dcf1b0a36d40c0826f044e27d293dc8bb1ad149e63d0927791221d4a93ac23123c549c63879271061306d4184837ea4e3081c939926924e149ce0428e00a4d3033406c8d4900be49a2938c2071b3e03e4936829524bf02dc3b587410f02497c386813909d6161c70784f71c1549be3188e0ca4db121c705526b816e480409f526981b2034c6a488bb1ad9497e07880f724bd499e07080b6a4cb22743f352638bca17a472c4d2d9a5a1fa2930c2691c3d497e8db8db8a4bb03241bf525b81ba03646a2525984d235aa92bc70f0d8a1ae40d5838906420dfa92ace0d0bd23952929c8990eb9489e3879227188d494617a8b34a49f36e42f48dc4a49b172c8d4c6ad23522162925c72119f14926330865b19f1491e02a80a4a43722643dc51ffa3fe1eb2696c70f0e16486c6964b7b8cba33d25bbce0d1aae487c06c914c8fd31c2c5bb8b7b0cba1fa2922c17f248702dc04b92418ece225c3ad523f80ae02a2539c65d14e548f6387870b1882197461e407780c201dc91dc7150e26012c02681a2a43b120c2438e548e8f48ec90f87b124721d1c6ab880d243948ee70683a5245d1d2640780b70e921dc291cc7a90f621ce43a3874f101a465291bc741246b1dac05b523381c20a542208e1d1a96121c918c0b70ece1dac39c87410e9e20248cad19500dd48be05b83f50ed648b64488808a3334664157522b8f62214c4065229810a0a54387870b08fa1a446968c3f244f0964912d1990555488e39c8767016d48862458590a43f074c109521d874a0fd290dc259187d48661d284f707f5485e2f483f4a42b2cd470a51d5a3ca37528cec4871c552df631883a50a7a10fa5bcc08b23391fa63858b790fd22df25c2c9e513e2199c4f447e98cce2e12198c08504d6034c3a24207840e03e438787e9066238546b782950102034c55c81ab06fe0bd418a8da1157611f48fe4abb81e203dc8db8dba866303e410387e90e2a0cc41ce494381ee47f2198c33101f2081c3f491bf00c61c44387870b23aa35cc4a182691ad61a7434891ab1a7a091c57e8259157546ae07491aaa427036412380b70ece1dac39c87410e9e1e04907c06b2407000c09b51f781c211f48fb42ad855a02da4a1c7110d3a1a444a151f99b4a018c8d7823b01d246ac6ce51d584d6021423e91f89bd71d043c08136866303e414d8085040e1fa48df80630e2a1c3c36286b11ae22ae40d5837f05ea0c546d192031c5e483c244826d23aa37ac6de81d5231247140c580190661480e6d1829b010a1c44386869d01aa11f49018dbd01ee02dc3b587410f0204fc908c4eb0b0d480e71387150d8a1ac48c491c50316006401681c905de01d40fe8d4d1bd60904901520f9b46389c14d80850e2a1b143588e2f091247546de9189238a062c00c802d03920bbc03a81fd1a9a37ac1208918a3ab03dc8ea8136a41b013403a51e9809a45028eac7810e821dac06a80b68fd346fc03187150e261c3c386870b060e0e245a0837f043a030406481b90362006c01881cd03aa068422887e91baa36f46b88deb1c2a38bc716817f0a7a09b450547e9a4161fa48ea826904d635aa3f4cdf723d21fa2905c7150e2606843868d6f1bd236ec6e98e1f1c4209bc0bf853d141548260d5839ca40f480405b51fda3fa02da902c8910f01480e38589291256197449752018f0247fe448876aa3fb1db489ad13b026d081e89a8206a3f71b0435c85f2a3f30a5407091f7816e1a44156c76f055a47d63a387cea35f36941238d40a32b001c1fa513583aa018c36086b914f717cc10f4745852a466a220c083010a36ea198c2ef03f9081e044806301f21c54388870f0d8a1ac414282070e8a0dfc17a8307062a0bb4732839d019647948ca87e50662110453d91af05b6385c7138dbf053644d28d7cd8d1b060a5489ac0830e7b11d4070919a86631c4434e87150e220a141ce87e50d8a1ac417683310e7a11066db808308810cc66de8deb1b46389c6c680f706611f96044819517050cc616d8331026e47343f2473d811209a46dd8da11c2e03dc39e80a5006a012c8d78d4a8e7b1c2c0ca8d8b05b6255c4ac865d12b9110623a87150e220a1404486c50d8637ac6ce8db71bd203dc8fa80a9014a114c0ca810d226a0e7c22081371bee1dfc318873d102610ea8fac035009646bc6a351cd912e1df28cac70f06fe0c1c8e6804b232947ce0318074a3e300ec06b91ef80d602dc8cbd1970e9d1d16103874495731c541ce481589ee04fa3a2c1ab0e2a0e74129c063060e0872103c7150e22) (q (ReplayFast.packedGroup 6 0x4a5e4ab8d83252e498602f9260a52f49a46a19297070e4a72950c4eb0b0e372294bc3450d8a1ae43859297063e0cdc94a5297a4d24a5c1a2926906164a7294fc82d0ff21d9294ecdbf049a372a3b1c7bf10a61d8a94dc08901ce09e49235299871636f294bcdb90472372a4abc34512ae1fbe19b87eea52b444c4f64957868a043c94a92690d621ae43858dbf12ae0cbc4f5c70313d5255e3858956a52b1c5435886c506660bba8decdaf0e4e36ca8cbc7d90f6b220c3da4b6596ca34e2691c40b139302dc8cb806c8fc706940bb43458fc627241a24bc58496372a4e4c70b12e20db44f64981817a0314906489f847a36da3f1c70f0e1626021a2c70b0e1e26043858971068a1c54358870d0d8a1c3c44f89c91b8238d41cb808b034e1f8c0bc80fd05dd2ed60d5837e93932d8c8de81b1036a36fc6cc82fb119a36e244fc70f113e0dfc44f81b1037227246e4489f913e0d146e08bc51c520e4c691817581161c343878179176a05d2691c1b3139239225dac7150e2600b400c80fd176a07f25e2c08b0e2a1c34388870f05460e640d3817923ca00b400c828903f92ed613c81a4913f0ce43f7d2950e16444a3f5d2711c050d1693487150d621b141a282ed05e21fac54683871b6e36f411f8dca8fd71b1438a86b105e249a4386870f1b8237c404580fd02ee462408f80c5017a01d46a887e7848a392a1a2c3450fc749a4385832912ad1ca63978bba868b4a5436f82c324d21ac436087110e161cac39483450fce1fac44e88930fa61f8c16e82ff03d208b411387ef0bb2348a3f7c6b10d721c0c72583871c611ca694a86df058649a436086b90e160d143f587ef11261fec3f1889f05fe08241078bb5178a1ca432c85f4976b1c343858bb50ade2eea94ac70b13d92726386870b13da27242b789d2a4d31c2c9348afea5271dbc05b52839b8222fc6d352819b322a346c0527f9b4a22fc6df52698e5e2b9a931c2bf05bd4986075920ca4b3114472252098d22310a8fccb351b75466615f82dca29b39142418e4ca2271cac4f54b7983620dfa5b2c7331a292d560d391e4917f06bc5bc419181161c343878190917b022c386870f006e00e46ba8d8f032303f40c881768eeb03943f244358eea22643a8423b854608ec07c8207086a4a0a2bbcdbb0c62371a21ac2a30476081c21a822f0492384221ac2a30476081c21a8e07046638f211dc43505462d542bb823b1c0e089c1188def117a353a11dc2a3045e08ec1238de71a9222f602788bc8e7b444c6a14577a4121ae4362870f06fe10d45aa832116f2110489a871505460e748dd870d0e162a4453f8a87117e1cf434180cb0d1203340e4919913ea16342bb81571b912d56387920906fe10d418a8b5496b31a843404b558e2a0a8c1ce86b10d721b0c381920b0a162d548fc914d16b22d6c27b8e59049238da5acc2a32416453436186b90a161ac4381870d0e562d942ba8b58a4171c44385848f1145482621a82a30e2a48228a6ce3b0492399a89ac28f0522380255dc48f0b1924e67108e1d1576205221ac2a3086a49c448c9135229a24e418391e11a92092c70851e1809a22f249cc435054649c448c9135229a1104385870f16c60dfc06481b90d061a2449c8e0124d2383c14782ad1bfb121470549398546087400d81d5117a24e46ae823d1bf945361c487150e261c3c0cf914d00c60c1c5a0837f043a030400d80a50e7223fa8a6c7150e26067c6e88db91b1205f447f43098e1e0c2289ac2a324e21c3c0d891b706fe00b400c8307066622f46a481fd047a379a546c0fd236d24e611f824b1a92351c0ea88c28fd302f40608b828e731ce43f48d6302fa359a3f4c18302fe360a39ccd851b6a06046b44435886a1ce415188bd003246dc48c82270fd122f602f87110e1601d405f88a38d421a0a3f4c70f126a1c3449c804f247636dc0ab88fe886b1ce41c487150e26496c21a8019236e110445e88a304624a046a2805500b2068469e8d3f030623fa21ac435236e110439c838924b622f43f488a292531c2c34086870d1211d415648bd9a9608c448c48a385221c2c8f084750d0e1a0c2f08689229a487a21ac7390712496c14882090e1a1b1438586c3005a009c01788bd017a03240da81b90d0e1a0c22885e10d12228c0d880a5088204344619281086a482a461c2eb03f910d6386870b150e2a34912843516ed228e013802f0e1a1c2c0648451005a0a4410486c50d86058c220810d023207f49408a87151a489421a88a2917b00bc013802d0e720e2492d829104121c34385870f06fe0ccc0fe9281150e2a3445e919b08ea10d4343868308a2178434488a396ee387a3f4c23112511ce615187388f6f44d4337c76d0f5e02dc33782188e9702dc8e887b88e83225c3db473981f249c414a82070d821ae446180dd114611f43f48087016e1d9c39c875b0bfa1d0401a804b009e01448df8d2d0e96089c6b58df308b20262696d27f24b235ba3a0c2070d721b0446188a301f249c423e87e901ba0a5404380b70bfa1dac3a087ad00be1c4403a8b4101c60bd48df869d251e08cc93186911a5a388a3f4c8a300be49c410380f90e261c44386870b0d821ae42fe869d0fd249840468451089a00741d391b908e5498692a869115ee08cc72f47e980be1c4c388870d0e1602fc0618075003a012c0278051237e) (ReplayFast.packedGroup 6 0x89455181a7036606c47248de11c42035c04282990fce02dc55bc7670ed6225c448879d0f024b323f3c1b308f2395a112caa30862069c0d981b101920314060870d0e160bd43f38e0f1c92378406b8e21010a0a649748dfb0076074455b91f100d61d3c44b88050e6e2d5472e84511cae00c41cf83a7044a005472885e1026a10141fb4b5588fe395a55bc7e703660bd42188e0f25d237ec1228e668fcf10c43f388cd9c0210c44668dfd036238245aa8085053202dc3b388970e9e3844210806c919b00dc01c8d6d032236223f3c47b034e06c44668805112e1d3c55b803b25d6376406b87e700d54bae55b803b119a201444b874f034e4bb46e980d725d601aa978c2a11c494bb6466880911221dac0428299258f036c05b4ab7919a2024448876b05ea069c0d892e925de37c46e780850532035c05b48cd85ea2a8c06292c725da233406480c100ca1c343858df708a237d41cf83a709ee2adc1f952efa5d237a2976d2c725d947b606480c501821c343858e4508a2390c018839f09ee47b411252ed85ea069c0d880c9018a0304386870b043a00c42288ddf1c8a387c042829923e2091472f52c785ea05443f781a70362021c96386311c32374c15092e91bd247c4975c2451c454ba606288cca58f0bd455180c5258e4ba497585e1243223346fa4b5f85ea03145af52eb8192031438582250d0e07546ff52e9810e2a8c0d381b101921c2c9758687010e178490c8e431bba4ba470e52eb9c9a379471292e9853247c2963c0c5043a088c0ea85e1243246566fa82451cb12a8e21881510fde069c0d981b1117e367c6cd8da71b5e035c96a8da1010a0a6405b87670ed6225c448874f10124b1c17a92e91b5a18c46d98aa323294ba606480c501821c3438584511b5600c41cf83a7044a36a42f092dd880a0fd296bc5e1043d4656064870b0d0e17846d58db108224652963c8bf036636bc96a81b11b4e368414c81a71b36035c04280b70eda21f43fa8767112e208c064870b25ba36cc3418db10d1236ac2088e3f8b36129a551c8bf0862367c06288cd1b3a09146d8443182a21fbc0d381b3036222fc06480c10e1a1b1435c870b0e1e08241928e3f1546366c6d38daf01ae0a7496a92e925ae4b1c05b8d650ece1da43b58037112e2264448875b0e761eb46d081d3086208640bb85e102f61a1c04a8db304b21c9c5ee52e98362069c973c71507314b0e14e8bf8a35b2cd46e94bf9a41e214c3d88211001e00148d64aa39c7e06cc9618bf9053a4b9c551920f10a61ec459a8e20a41f1d5c3c2920ea5cf4b0c5fc829d1c7e069c06b80cf1ad206446c28dd301e62cd4971d1b1026d2a8e9618bf9053a38fc064870b154621f43b687af0422085c00585e1016e1a1c970c48916fd2a8e9618bf91c7e22fc0d886c50d7208241928aa325c24b8c55652e5a3fe085a971c6b90412069c06486c10e161c9c6f292df8bf21a1a551d2c31c7e22fc0d886c50d720824192870d15452fe671f88bf03621b1435c8209064a069c0d980c10e1a1c3c45e8dd91c92035c035874f0ea61d5444b889110fa1df43d092e1026e04f45fc80f10ae64b7a970c7a30f060304386870f026e04f4078856d25bf05dc0bd81c0a587069c11c92d12586388a96ec72706ed4b6e05b83770eda21f43fa52d181ae378a961ce3f02a21fbc0d381b301924b0c43e87830f46378c966c0c10e1a1c3c09b81bf01e24b4271fc1b11c7e0bf496692d98472392a71fc1a703621c541cc88bf258e359401b81b31b5e4b540d88da7053a069c6cd80d725ae02dc3b488990e761d9c44b879d0e9e1d6c0a887ef01821c34387806b041610c471f8176886322fc0d38d9b01920304386870b005e03c407e8451002a36046d684310306025a963c8bf036636bc96a81b11b4e0a740d38d9b01ae4b5c05b8767112e1e743a781911b0200e4035822b1b3a4b1c94d52d7810a368296ac4851b554b360d381b105fa22f46ec80d700d61d3c44b87670efa4b34969c2971c314b460bd8176a59b06c40d98e49259a363c0798139259f13dc72152cd8362069c6ec80d7036639240c88d7501024b2e23d80b6a59338a417e8da2a58f05ec0d388bf037e366a962c1bf1b9d4b0e14b81d3010a1c2c3b687af016e08642f086690d0e2dfc7344b798e1e2de28e8c015016e474439d47bf90a61efa95fd2bf1b994b0603081b709fa052295fc3411c494af62288e2c90032244400480f8ff2203a920d241016d474e1a080b723a6056a284c0b7094e14243b344358072035c0be806d086a044a5aac0d7019e37445aa8d6ca57738541a08e28a5730f2488852b782f605fc94d8d72a56b49e40df52af81ae06fc01b92af0f45094e0ea8252a5670d040ad52ad819e4ab2958c0370072361c6b1929b1b194abe036887d0ea94ab604a806d255749dc3af52a981ee04da953c34104bd1506258856d0a814a962b68d06a547021412f52978cfe1c4434c526981161c54389870d0e1e006402c805502ee05e40d381a493d31cac4f647ef868a1fbc4f451e181ae06fc09b8bc5a40a1e824f5c87d0f7927a635c86b10e1627b439589ea92af0d149348715252e36f45e289571a86091c1188dbf1b720c1c1cc4957a52e36f44ab8d830e221c2c8f08dcd0d3a1a444f44bc592ae360c5e28d43253b017c026918a978b4a5c6de8bc524d1)))) (q (q (ReplayFast.packedGroup 6 0x17843448d89042d1f3614e81910cc647e43d888530ede1d5c0c88dcb01b611ec21080b7000201ba337c1910472372c11c82fd053a0324385870f01061f349688dd303a60d045ee83730fe61fd4448887d0f5a19bc10c88df1bc91f36118823505fa06b46b68495068238541c98e16892b1c34387849517a50cc621887cd25b206443e68dc10416376421881331136360c6f382fb1c6a06446e08083259a02f406081c707264b2406c82911baa3934244919b04ce386419882691aea491c6f84dd58522032438586870d06178434482131b13452c15747cd8266082c44d8d830862495c3e68d89052e374a6c4c1911b6a020c064870b1b120bec6eb83871baa03646f78de50d0e1a0c2f08689055e1f2c44887ad243e374a6f7cdd509122aac6e9489b835a06e46ec48879136221c3564de7a59a03dc96982110f62214c3c292cf027d36268d687b110a61e149544d839c92495c6f04d6d8472399a466c2fd053a233255cc1d306822ad6133825e919b06b407b870d0b0e13ac09f878310fa1ebc8d687cd8472378a331cdc9035a36d224ac70f17ba15bc5ea44319c0206446dc81330416374492b8e0906820a64064870b0862384c3418689035a383c6fe86c50d720c9438781c7092a380c1c98e0705f2257a24ac1911b72020c05e80c101b20ab4133826b04d235b49238de68863082c6e881ad1c1e04cc92b8e09032236e438787271c020d044c2420b81ae36240dc820b1c1e37f421883871c0e12547098e0124e60a6c92f44959c1e0324385870f0d060acc708824d1c02166c5448ab504b22b9a218cd89041606f406487110e16380c55c88a324e1082e0dc80d703220324060870d0e1610c44668d830f421e8c448887d0e7e1d4c3c087ad0eda1f3424a806b046208341058dbd1c5e020c07b80b7002a12041cf92bc892b035c000800302721254118820d259638ba24ac4951c5e13dc7154495806e0014000803501ae0a44331817b0929360e46681b901ae07140df817b1b061df43c1889710fa1d3c3e3876d0f5e37bc03580350002001401b86630b3638ba331c0c9017a0304385829105520abc05b821304ce1a2433180a50d0635fa6f7c231047238c26c1c0d7038a23340dc81910e1a360c1188dbd1c5e03dc09c856d0ae627326c1c0d7037e05ec0e292c50e2a06f4466839d037206446c1808301ee4adc09c87cb0f9e37bc44888531c5e1d4c3b7829100e6124c05b4d839b6e37246f7813901e203cc6c1913180b244c2962c8cd01ae06441158d730e9e1d4c44b88910efa1e843e581c5037e4adc6de8291055209a46dd52b782f606e407b817d02fe04e46f78e2f1afa365414882a92327099c3f44def8e1a15b4570c57315c1233621882fb0372035c1c38e3b119a37bc6b9875311221e84551c59b038923360c88dbf0106035c95b8e1723260a5c965443181ae064455184311b7a36ec14b8bf9046a0e1c6df44319546035c04180f7255247843be878302f605fc44b887d0e9e1db43d78d73119a0e1c2184d73845600ec035443181ae10c46b982351ade0a5c5fc4431a53610c411a8dee9b13035c0c88d8925ea2a8c97c8dc11c5203dc95491e10efa05ec0bf8897258a35d43a7806d253600ec6f852f99b124bd406b81bd0e2a0a745fc822b04724be407b92a923c21e040bd817f11221fcc1cc8373068235bc94d8de8a5f306446e552f59b1206446dc8e0925521e0444887f31c024bce14c920786820dca6c4c1bd026606440dd80d7240e36e470492f51ada4bcc0bd8d8925cd4bde11e803b055201ac93b87caa5e706449798db8a5eb06446dc817f25e74bb41a08e009b13020c064870b253638046f3829906820744976817d1b121fa413382b304be1a0c3dc8e13113249b48e552ed81ee020c934815aa40f06f409981910376035c38682fd1b8203dc976817b240e06fa976c19105fa370404180d7026602f406092c525d600d401b803b007a35d46f88e41014a029c94d826708c64b247228231052211dc8cd52eb8322370407b81bd026606ec06b870d00da1d3c44b877d156d4b360e98e18a40f481c3d052c58816390a934c70d0f1a481e4488781156f484409c4aa381ae08c41488bf891bf178434348cd81921c2c70a81d3052e02dc10c919d0bc21f9e3438e328863035c064870b17f201ac14b829f000a08542f086871c4906460d984310322233470741919546069c0d988bf0fce089423d8190844b1ae436180851ba6387427b850b0b36237a0c8c7e71546069c0d981b1117e064470c8dd301ae2adc11280b6956f374c35c870f0d86142c70e859b09ee33641b78c24844b2a8c0d38dd301ae089455b419181b6089455181b10322000c45e81370532481a0c8c0db0fce089455181b101920314060870d0e161c3c0c88177005a00bc0788451026e1e0c43e876d101602dc14c821f1c8a178490c8e4291870a641478e2883231f9c55181510fde069c0d981b1117e1ae438786c31186036c0c880b70532096c6ec850b1c8636162cd84f7184906461128aa3034e1d9c3b5889711221e743c0813701e64b346b481911b09230e0bd81510fde069c0d887150e26023c06781a525d6099c12a826d016e1d9c44b879d258a0e5c0ea926911854bae06787e7044a2a8c0d880950ebe1d7444888990f021da409e80b709ee2d5614c8e428fcf) (q (ReplayFast.packedGroup 6 0x1dac3c180b7053236ec71081b70b0e3684275927381ee04e23d8c70d07f20fd427583a50b0e1ec292fc0c101920644220870b0d0e178455b841124961a0c92cc6891c7d492e386870b104e20b444887f910121dc41fa80b7073e0e9414c91dd88a2387a718c59b0a112ade33180c90e161a1c2f0819108821ae438786c3156e1fbc6e08dbb1b960e1c0d581b5037210446df8db50a1636646e4824d0b3613dc918825b18492ade064870b0d0e178455b8e4b036a06e42058db12496399a55bc0c90e161a1c2f08411156e226c7188dd90352492c6d34e318822198c1c381ab036a375c6cd824d01ee13dc03991a70271226e44d8e490356378255bc41101921c2c34385e10e1a38c42b581b9234603dc8ee83f5101621f43c18ab6a3bb001c9754e318822032438586870bc2198c7188e49070e38ec12680730e9e225c40283f5074a1ec2718c41101921c2c34186890d0e17848ee81b51c62492e07b919ca3bb0324060870d0e16166c2538827112220241fa839f074a4962718c1bd0cc6032438586830d1206440dd83871b4a166c12684a700e61f9e93b88268cc7082c0c880c90e16198c6de87e71c5206d40dc82071b4638bc34380f70bc238c47158411090a467627b8139227a0fe23f3c66301921c4438587e7233a228c71947e78cc61f9c7154b7f8c621c8c6224b5f85320d04008801302c210dc13247e7832211043318e15053202dc3b5889110120324060870d0e1638c420887e707ea0e7c1d292bc8fcf032438585e10bc61f9a550c4510f9b00c410e474589ee1c9c616466381921c4438588a323ba064410584410e1a1c2c1038dfd0cc6226c6ec8dc11c9a386472481a91b4e03dc3e691ec8cc7082c1038dfd23ba1c545af8aa1073206b48ee820b040e37f45af8191088202dc3b3876d112e21f43e387f50e8a1c9c3318e2106820dcc17a92e9249637ea3a2c191041611041038dfd016e1db443e87f506ee0bd41ba8767112e1d3c8ee8b5f0e8a4bbc44fc03b047a01aa3a2c191041611041a087ef04b24ba444f874496bf064410584411bca389495f81ad1cd22dfc05b87670eda225c43e87c70fea0dcc5af924b847a09a415447b181920304386870b1cba114472b839f074e1ec2550caa10912121c0d68e56a3db11ec05b876b112220248f682f51c86491e27b926aa43b38640c8844101920304386870b0076074400a8261073e18c492c521781ee37aa8eec715037a082c064870b22961a0c1038398a34b48748ee51a39c9206dc6d3514b8e221a826fec8c3052638626f7c59b0842129a6f3c4411b7637560e9866e9b1312146e2420b841635b60648bdd8e161a1c36086b90bf10cc61a08c2e8417082c0da83310f0b1e1414f82a11c111e16709829d1c990cc606d820b035206d419887851c2637947268e691c4a06446e6808316fe02dc3b488990f721e2c06480bd01821c34385834103a6097c133918302b6057c008853d1cc211342288e5b08a60e9c729840523ad1e1606d820b036a0cc40c887851c1e39246e48e2106822f742438e5697bb38840e981911b92020c06480c10e1a1c2c05b87690ed6226444887b9101209943188e5d08a2395c1cf83a70bd21ec696e8e508f0b122406d819101920304386870b0f0a1fbc2208577016e11443b5924f1b8a0e7c1d388911b86202496e4785841606a43c28dd30912036c04180b70ed6224440487850f621db443e8851041606d470c872711be14f470f48df8b3615f2466c70d1c32387c393853d19e91ec606480c10e1a1c2c228839f074e386c70087b11c391e1606d87848f6317a496e478581820324386870b041606d40d48489010602dc3b6887d0fea1ec4228839f0ed6224440487851ba2377420592168f0b082c38580c10e1a03240da8489010602dc3b6887d0fea1ec422684530ece225c41187851c86166c20584a08f631c3438587850f9a39123c2c72706820dd2218c70d0e161c3c6ec8ddf068218c429e8c348417082c2188da08cdf4694109443184160cc46d792d51b3e10c40c88d990106032438582970f0a36cc34385e10cde084c3d888530ede4b1a3c2c20b1b3e0a5c1988daf25aa06446cc870d0e161e146d687cd8a7a18c49254785886206446cc808301920304386870b089a11446d58453005e00741cf83a70bd236a401e840507ea20144038809112e226444887fd0e761dac1df8015016e132407a80d7019e36046cd8d65032a04a2198c20b036e367c198866f847236c224ac6c10d721c2c38785fd18790cc610581b71b3e10c40dc8da7053a03243858331042617843438db30bd236aa218c1d31b410cc60db820b035a366c06b81911b32020c6cf81b91b4e0a743d888530ede02dc3d688910fe61eec06486c10d721c2c6d081d306820dd4132866b25be36ca105c6c50d7204cc105843106620da417e83250cde1f3446f8bdd019e233417e829d06d204cc0c881bb092a4aa48d18e20892b03dc17e829d092a0d043c28211039e38546f48d6f038e4a6a3c2c70d0f621eb442988910f0a1fcc09f83770ae615d45fa4bdd85fa19bc9614aa1890e377246fc20b08620cc417e81330d8a1ae41b483250cde1f3446f8aa1119b0bf433788cd0f992a863878e2106822a8246fc29d05fa19bc06c88df0f9a020c0c88495257e1c9c24492da91bf032438586870d06) (ReplayFast.packedGroup 6 0x1a0c3448e571bba37bc72c4153832211041b8847902a637346dd9193053602da0a9c43106e21c34385870f1136054c3d88c3516fa06e470c8e4d243a18c47224b7d8e1a226c0a9870b0e1e1ec461a8c3916fa0dc40c886c10d7206ec07c86670be630ca3d8c89b02a62df421887b11b0206e49768da69b03226c5be847906e2064422081bb01f2360405b829b234603dc6d04d818f62226c6c080f71b511ec644d8b7d08f20dc40aa87b10372468c6ce489b96fa10c41b8870d0d721c2c36181bd035606b444d8e191c9a48746d3850b09ee3914318853d1995054e0a98b7d086211e41b8819108824b2496e80b7257a1c3435c870b0d86142c0dd91bd01f14b765be819108821d9c3b4889711321d3c3c5815d000603dc03684111b614b260a98b7d086211e41b88191088205646c080b723464af60dc925f9c320a6c72651a383220324060870d0e1606ec07c829b1b42388427b853d0272387c3c1845110fa0e7c1d3880b07e6101470d4d818ed622443c08767112e1e745be8431037e36026d4cb7d08f2082c06480c501821c343858daf0a7a36b4228925f074e36a25bec43108f20dc40c88441026606d48d18e191c9a0a6c05b87691132204c90e8b7d1c8948760c8820b088211e421883711c9a386414d80b701920314060870d0e1647b6228925f074e39020a9c43106e2064410584410e1a1ae438586c302ae054c90e81bd035206ac0d6889b1b4e142c70c8e4d09ee0a6c665863123d948763d881b906e21ec407c81b50e1a1ae438586c30a1636748dec29b1b42388427b8ccb0cda333a6cec7b1036a198c1c3817b086211e40c88441016e1d9c3b5889711221d3c3c08d8102fe367409c84f71c7635f494d8dfb1b4b09048f84d9d9b4a359494d8d9d007609040354d819136366c53dc4f702711ec60bd843108f20dc43318191088238647268dd9053605f40bf80b71b1e35d43b4929b0fd222646f882670e761ee490e443188f20dc40c8820b0882031495b80b70ed21dac3b68899112221f43c587b9101221448c98431035206b42c087b1237a056c964800f01ea03dc12f8d8104ce29ec3ba8d9d04da35928dec1ad0352064406480c10e1a1c2c95f8341257a36847108e1f081613dc228839f07e51606220870d0e1e160461c816101ee46f22c0d2bf06823684710872709ee16023d8c191088211e41b892b7016e464c0ab87b0a5b3032405e80c10e261c34388870b014a02ac00e805708a211b23d8c40b0322082c220847906e24adc05b876d10fa1fd43b58891101203141b985e106ea0fe42ba87b0a5931b0c35c850b0e1e38946d087451c41464e23c83710416064406480c501821c3438592c908a2497c1d38dc288630644220847906e24adc05b8767112e1e7421892d908620644220847906e24adc05b876911321e2c1a0919302b54b660df8dd2a563114c2264ddb9ba605f46c5443188620644220847906e24adc05b876911321e2c6ed834102c2464e008840b25b1376e0bd8191088211e41b892b7016e1d9c44b874f0cc6374c205817f1ade4a6c6f48aa1807601b2218c17b0322110423c8371256e02dc3b488990f72198c151815725ba2a84218800500764ac46f48d6b2326097a6cac40b00d935de22984a0886306442208371256e11e405b876911321ee40ab876b11224b74550815502f61e043868431036e161c2758d771b2a04e46cd4d9582fa04e46c04d778322110409c8da11aca36743f48ab583a22ad2550c17f1ba6373c0e8826d04bd10c61b884790322110495b80b702ae4b740aa817b0ed222643dc873b06d2032406280c10e261ac438687110e161b0c0dd843102fa05fc6ca80fb1aee2a846ed911b09c20f2c228803308de07343f4801504ce0e9412f8e1e9b2b1c3c6cb8d950b361c9c61d4aa18416032406280c10e2a1c4c358870d0d8a1c4438580fb1aee049c09482ed09ba376c1858aa108d9376e06480bd01821c34385844d014e35ec29e8d7c9aef082c1b892b708f2064422080c500b6014c96d8d768863082c1b892b706d211e40c8844101920314060870d0e1637946e98de125b610c46ed83a708a14b7610580c514f71b0435c81d514f54b660c8820b088211e41b892b7016e1db443e87f50ed6224440480c525b14b6e05b876d10fa1fd43b58891101210141d092d987ea4b562f0837384460bd41b952d18036087a967cdaf1b2a35f407b818102b54b36361856b0d72142c386870f187230b429e92cb89ee36b2964c191258b1fbc2bb8dcca58718c421f52bd835206b46d08e2109ee1c9c29e8580a56f0a64978525f8ed62244404839f0062101496b83f4956f0bd410e437188f2032438586830d121a1c2f08191088203043868ab706e2388c14c840b016e492c3b584a31122114c404844d07ea0e9472f4371956e032438586830d121a1c2f081910882030438684112496497c95b837107f20fd427b839f074a11446d681a91bbd0dc622080c901821c34385870f1012202c448887d0ed61e0c05b82991ba636ec0d484a31b42114c07b84f7089a04fc70f837106d614f461c52b781920644220870b0d0e178455b8411257a06b495b8e20a57b497c064819108821c2c34385e1156e10446e992b7853202dc3b8880f0f61497e064819108821c2c34385e1156e1044386925f0f622024405889110fa))) (q (ReplayFast.packedGroup 6 0x38bc1c38e3b1cce093448e518788ee02dc3b38769112e226441187b9230d483e17a8e5d08ee036c04188091016224443e876b0f0602dc14b8e0f23bb0c549548da8a3831f3c72b840b074a02fc061847701b6007c041870b1c420a6405b87670ed21dac44b88991122208c3dc880907ea17843408689230f128c229843308aa115c1318e511afa3096133923e970703640678d7091bf237c05b48d39046128a3e7c1530e261c34388870b184a1a0c3e7808d089a2e0c22847cf8e163094341801f0f9e14f40a9870f1c8a452c1c58df51bbe166c4694df5a2c60e1c8dd4c25803e1f3c8c3853d01061ae438786c3091a39546fa850b1b524b3427b856f1849461e29e81530e1a1c4438591870d06387c0468451004a458c3505187891a387a3e7c1530e261c34388870b0f9e0234246844d08a21a0c5c1c025074e461c06547cf8f9e0a648e0853d003e020c3858da901ee036c23d80b70ece1da43b5889711322244411878b0f7220240ad91dd08f6036c06180c7017e39542058c1d1706097a3e7c53d0e1a1c2c70f87cf011a12340128450a383018400f81530e261c34388870b0f9e0a648e0808d091a113422880cb0d060e9c8c3d18708e5470629e80830e16036c23d80b70ece1dac44b8891104620248e091dd8d061a1c34485e11caa475e23d80db0816129c2b683f8a383020c29e80db08f602dc3b5889110121da444c87b90f161d9c44b882300c2054c06180bf1caa102c60e825f1706056c0788011232b0fcc6d2c4eb029130760e6801303a60fd496b8e0c970705ec389871104ce2e0c05280ab00ae11b25c1c47b0e261c44387846f1af6024c60e856f09412df60bd80bf018605f40bf8d93170635ea3e7cb7d1c39007e0ab81591b4a007c6d7808302a61c2c38791951c920dfc17a91e11bc20e2c1c48e2f1c76388406c8247051e483c909885308ea1f3c34191bd8d120aba8c9c0250195007e388870b003e0234386848d089a1c4c22883a708e600948c951a384d208ea8cece1d1b421214205919c803f007c29e8da502b2055c04181530e1e36a4722837f08f60bd48f08ddf07160e247168e391c3e36761479212803f14f4386870b0682367400f8025018e47726d2c1530e1e01846d291951c920c241bf83151c1e399671d823502a61c3c1bf82f50e261c34388870b01b6468c7328e5ca347020c23b8e21052e4a328cac3411c4136960308d9d232a390c0a983090a7a020c389870d0e221c2c6d28df51ccb0234246844d08a2032c34183a7056e39942394df588f637d26d2c0611b3a14f46d251958a7a01846ce8da50e221c2c041853d090a37d4046870d091a11343898451074e11cc030919382a61a0c065918781ce1a826fac1530e1e391418480db06fe38e417a83151c1a0a5c6f7c1d3046a461c05b4da580c2054c389870d0e221c2c70f808d091a11342288e19074e0c2423980cb01ce39926cec3411c3a0d045be4d8181ca032a5bec53d02a61c4c38687110e16387c046848d089a1144229839f074e11cc5be808301b6102c8eb4b7d8526032c0738e1491bf1dac93b806e82a7036c0a947e9984615cc61747459cd213dc6d943718d861ae4285870d1c3236847108e2509ee1c9c66741918e1e1d120aac4f71845054e0c881531b8a054c0c8844102aa0dc40d481ab035a2d5444d80b70ed222643c587b19b56387472180f706820582331c00700d90dc60a9837103722d5470e8d9d1c860d045be43718cc60dc40a98b5501f20a6c70e466386e2198c0a9889b02aa064422080b70ed222643c587b1070e06d43f4815d01ee36aa3f4c17b02a6198c0c884411bba38dc0bf8d79253636946fa47b18ed222643dc878b08821ec40af87e90682390a3f4c76d10fa214470c8dd31c42389439388de8f631ec472183410fd11f366f28e4d23060d041338161001e097a3d8c70d1c323884712872713990dc60a9889b032211041b88d81105a06d43fc8b5504171dc405b415582a606441058441019203140608155035606b47218b55113602dc3b6887d0fea1ec43e64b7f86821c2c3878b7e9b5336bc29e8dac8f9b38741a0870d0e16396c72b853d0e4e39541bc845105ea1f323d8c191088203240a9815503562d540d6889b016e1d9c44b882301821c3438586830d12396472b84210a7a128c9588e5482ab05543d88d9d836e06e40a98191088236ac6ce80f724d12d565aa8e1c9b3b36ac70e8e4301ee4aca3d8c1570f6202d45be473f91221cfa5bec17b02a6198c0c884411cb2377470e842102fe1fa46bc87bb253622448ca8b7c8f6305540dc87b0956b4adc92f47e982f637740be817f1b2235e494d87e9156a37d23d8c17b02a6198c0c884411bba3874721817f053235e494d919523e237d20aac1530322110470e889b0f6206ec6c080f9053602dc3b388970f3a05546ce81bf1bc136760aa81531c3a06443d881bb1b0203e414d889b02a606442208ddd238236aa0aac1531cae06442208153113638743d881bb1b0203e414d80b70ed622443c0815502ae1c3c6d581390ada15d461d4d818cc606440dd838702a6226c1b88e591c6e209c126889108422df63a980728f63054c3d8889b88f6395a3d8ce1d036a390c14c8191088202dc3b3876d112e21f441187f506e2395c72182990682396c218c72706e90dc60a980c90e16) (q (ReplayFast.packedGroup 6 0x2df2976c70d02a64bae23a858ca59349e40e24b7da5922df49758b7f1ca94bae5be92ea9cb31c2c3418689094e108472c52eb8e1a007c0a98c1d0b191a3e041868e983b123c72d4b7d803e054c386858d25920a6404180b70ed222643dc92eb16fe4bb4031876b112220241a0840b183a097c1338063010602dc3b6887d0fea1dac44888090ed222643c58b7d25ab4b548de4b7d810600440ad817b16fa45146ef52eda5d64b2414c808316fe383492a81d30cde08e472f52eb803e054c38692eb15763982975d2c90532020c05b876b112220243b488990f721e2c00f8b5f25bb1c3496e52c9803e4b243868153239d4b2600f9269234a4b24150801f010602dc3b588911012387c70e92e18e1a0e9496e52df82a6468296ec40b24220fca966c0b70ed6224440492cca5af0a8404180b70ed622444048e1f1c023874966c5e924394b2600f8e2524d3054c6bb523785fa2fe2913c47908ee3952907c293053a380a6f7c7110e16228a6bbc70d15751a3e07b837585fa49aa00fc01f06ea1a3c72b8def01b60de472488d59cd20a6c243808302a61c3c05b876b11221e0446a8e0f06fe0bd418a8c3ba55236ba46ac29b090e020c0e987cf0bd235dc337437981b6020c1a08c3b1cd2395c243829b016e1d9c44b876b112220243d688d500c61db443e87f50ed222643dc8823241e46f42f0821f0446073417a82650cce0de2907c29b011a1c34385839f0026113c132845324d2197425148d59cd20a6c72b848702a61b0435c870f1c1e17f40e985e9043223541fc82f505fa13ac0a68dae9bdf0dd47104d77846238ba61dc40b1cad1a3e06d868e9853178c61e4aab9c1e39a436086b90e161c3c72b85fd0fd717a461e468f803e0dd47348e5d0906020c0a9870f0d1e3924710829b0fd6383c1bf82f5062a250c6d447eb803e0dd47348e210536020c3e78aab1c5d1f3e04181530e1e0dfc17a83871bde38ea347c01f06ea39a45bf8e2086eb036c614801f0f9e1fac1ba8e4d05364b8404180b70ece1dac3b788971122214c411880910fe1a3c1038e291c8630b66168691086219d2347c01f25c2020c61487cf06ea393414d80b70ed622444048767112e208c3ce868f0e161c3c9648c45187610c6046870d0e16102c623865b0861311e205808d0e1a1c2c623468f81060a6c0ab80b70ece225c3ce9237016e1d9c44b88230ed62244404808d0e1a1c2c205868f0863129c251856d08a60fcc1cf844e86eb020c1a080db05324b8405b876d10fa1fd42188374988f46f41fc839f0ada35dc2274375a5c20a6405b876d10fa1fd43b5889110121d9c44b88231cb630b41ba4c418bc638423f5c0db1852007c6238e4d05361f3c9708083016e1d9c3b588971122208c620920f259a4b840418e4d053602dc3b5889110121d9c44b88230fd617a434791d68fd71c4434e8e4d0536020c3858e031c121fac3488e071a6e091c91352cd901230b2907ce4d1c162aac7154c41803e4b840418c29188e393414d80b70ed622444048767112e208c3ce86b90e161f3c36085fd0e1e4b249078c41188a196c9668c3b9c860e2c61d8ddca59b102c2f48e3f1c120e2c6e8520f81060a6c05b8767112e1e740ab920f25794b262b78c2d1c860e2c0e28ddca41f1d9c44b879d241e48de72192370716166c6ee52bd9c120e2c0df8dd0a41f1dbc429887f0536483a91bce430716070c6ee4c47803e1f3c614808306820a6491b80db0e4e4b84623523f874e039c239523781b6384c14c86b90d8217f497080b70ece1dac3b68897112221f441188090fea396c9708c2d246d464e8c98450985b102c61652378e1e31041bc820f157930b6046870d0e1615d42b783f309420e7c229844e98531c2c00f92e10106054c35c870f0d8648fc72692371c3a38641bf820701b60bd418a838b1b42142c6e980f709ee47849358157185219b461652b38e161974330923d02ae29ba726c0f91c9948de91f801f25c2020c7128e011c320a7c06d92370f5a1e0414f81530e1e0dfc17a928f127208d46d083091c2d48fe00f80db23ba48fa934d2b706e947769708083256e02dc3b7885310fe1db443e87f51c4a1c9c8ee85e100c6088c17a8376a47f007c91f8e24a4bf00dc04c523f8e4e007c970808306d21e1405b876f10a621fc70e8e01241f17a48eec68f0ced311e05b876d10fa1fd41ba48d79cc21b0435c870f11ad2aae1188aaa91af17f492a8c408f9f14f406d801f1cc24b8404181530e1e483c70f829b016e1dac3b6889110fa1e043d687f50f9e018c46b8e4506fe0bd48ee48d79cc21c4438783410e4e235c065923f01da1a747168691188d48fe3878ddf1877166c61d47cf8536054c3878e0d0f9e39141bf82f51ca1483e00f84909ca32cd411a82311c720e1c71647cf86820a6c218401f8e1a1c2c3e7801f011a123422684511cae114c1cf83a71ca2101423c80db0e161a0c34386890bc2128c88a91bc803f1f3c00f8e210e161a1c2f087cf1cba054c38791c11c920dfc9078e57243b11dc1d291bca3831c2c34385e108ee036c0418299016e1da43b5889911221e2c3dc880916be395c8dec40b07e9007e3e78e5d018602fc72b91c11c92007c7105187912e17843e391bd0d01007e387815306fe102c3e78e5d074a11dc06d801f01061c2c90783f50bc21a043449187051e) (ReplayFast.packedGroup 6 0x393c71b48e587e20e2c247801f0e1a23947078dd10b36270a472c48f07e20e1c8dd88e51cc935e614b8b3491cb0fc41c5848d070e007c041870d11ca0a5c6d28d791bbe38e4727c59b046a2b6a6bccd79243936962f38e229af30e2c40288970f3a30765518dd291cb102c0a9870f06fe0bd405b87670ed6225c448882310121eb447291bd00260862472c38b0e1617842f3868124b2378a471ce4d1c121c3436086b90bd217f447188e5019510f61a0872518710fc61f892ed087a38241f881530e1a163400f8083091e122c7218e4d1c8a17a41d2921d2492201c55cc899102510f621e847508f211f45ee8e5a887b0fc40a9870d087a16322c0c08d089910f61f88083091e122c3c280b70ed62244404843d1c164b84706443d810602dc3b4889910261ee4245801f0b02102c60e8e55157210f43188e1c8b03020c05b87691132204c3dc878b0d72123c36085fd0916031c00f8d790b0239526bcc083016e1dac44888090ed222643c5801f02a61c343878d790682058461980f1002203dc2f483f31b4a36ca6bcd2d71c490fc61f88e431af20fc400f8bdd1c9d4c2e07680caa61302dc3b388970e9e01bc002866ea60b03b40e54d7987e235e47215249a58638626bcc3f1003e35e492452d38b3215f2924c01f1c9f1c343878e571cb61c9c61c83411c3935e623a8083091a3954705829d016e1da444c878b0f72204c2c0cab90b0210e255cc29d017e030c041845308aa115c7278d7900ae387455c80a88b032d7c70e43f1803e020c38686c10d721c2c23c840b0b022f743c285fd07e239247048e4d0bd202dc67a8cf10ece1dac32e88971122208c40484a70ae64b4a1f8c58117ba1e1420584790106054c386870b016e1dac448880925a6492407683f1232702348c943f18ed6224440487691132204c35c86c10bfa11e400f808307e246f498292550bd24c1e9618e00a60b1dac448880908f2007c35c86c10bfa0fc48de93019c264be62f38e6a87e31c341d283f11cba39843938cf4a49311e42058bdd0ed6224440487691132204c3b3889710461d3c00f870d0e160cc497c808d089a1144229839f094649248de52f9881611e400f80830cc646f492a85e9087e383c6e8865b1c7d0cc600f870d0e1e39a46f28e250b360cc2969c3f307f20e7c1d291ff24aa39822c0c40b08f2007c041870d0d821ae438585811c9238249698e4d0f0a17f42f480b719ea33c43b3876b0cba225c44888231012129c2b983f8a5a711e4041848d1c8a36c490e85e71c9536c640488910ed64b4c05b458188f2020c0a98db10f0a02dc3b488990f164c042758581260e031c00f815325f1160604180b70eda21f4428876911321e2c00f81510b014c063b5889110121d9c44b874f081611e491e4db188f2020c980930509d636c4246847902a61da43b5889911221e2c40492cd237a367c983c0c70d8a1ae40a6839306394c16246840b08f2020c98093038ed21dac44c88910f16202496683f29b6311e40418db1260302dc97fc29925fb0a747004db1891a031c2058479003e054c3b4876b113222443c58809259a0fcc8de84eb25f2367e6d885e71c1e13dc6cf4db19cce13dc6d852fb818e4be60a48ddb810603c407d816102ba0d046ed52cd803e020c00883a502c24af61a08e1e803f036c00f528f8e221a7436086b90e16382c71585fd04621a4457e4159816e480409c401f803e1c340a981590b1948f6036800707e548a618a837ea3ff1c3438591fb811a11425bec6890e161c3c6228661187d05665be801f0d821ae4388870b091e39340ac8e4323f638ac34e82070d22382c2fe823115fb2bdc57e8667160547ee0a9870f16fa007c0ac8e4306fe0bd42478e4d08ea020c8fd83150e8f38743a38daaa3f7007c0ac8b7d1c861c3c0a983871c6e0dfc17a848f1c9a11d40418e0b053e08d405b91ff251d250e57a8af70cba2bea3a3c29b128505665be801f091e3934245847501061c44385840b259a0a6c0ac869d0e8e081c7228e290c621a4469b80b70ece225c411918f8e5e129a3a3c01f091e1c440ac869d16fa3934966829b091611d404186c10d7217f48c78e2d1c1a4954118922882b32df400f848f1c9a4b3414d848b08ea020c0a9870f0e8e0564722837f062a0bd44a18dac82b305645be801f091e393496687110e161c3c3188c4523f630f43308699188505663a3801f09162df40a9870f02ae056491e8e4506fe0e2c17a83151bbe47846d6523d88ea020c5be801f091e3934966829b231f02dc620c76b11222024970474796fa007c2478e4d259a0a6c205848b08ea020c032918f1882383492a8e450e8e08d41c38e389883007c24786b90d8217f45be8e4d0e161c3c3188c3d0bd231028c7cb7d003e123c72692cd0536122c23a808302a61c3c0ab80b70ece1dac44b88910f3a20243d692bd03a617a490e8219231e391261fc70f247a30fa96ec295053e380a919c0651c2a380411885e924654b3600f848b08ea2df40a9870f259a387c70c83a506fe0bd418a8da101ee04dc3c1887d10164b72966cb7d003e123c726848b08ea020c70f8e01053e4b3297ac48b1c3d4bc601b83a508ae025c3af889110124b72977c63117b1473e03180ca96fb036c00f81530e1a473c5be48a38e221c2c23e88a31cb54bae20b84a096fb007c0a9870d25d6))))) (q (q (q (ReplayFast.packedGroup 6 0x39647218e1d0b360d046ee88d126150dbe1e8808302a61c341b783c5156a02dc1bc858d1c910de63b488991026054c386858d003e020c7348e2106f2468472e43c588164b7c724801f00ca1c34385870f1c4247041a083c51cb90dbe1e883f100c6007c041870d0e160dbc55a80b70ed2226440983311c3239348d08e45011a47b2198c3d107e2018c00f815102a61c34387833101da032c46888ed0e4e4afa198c76d10fa21442b5801f0e1a1c3c1988727187215f43a3c3410b36374a1b7c40b07a20fc4031801f0106054c389870d0e221c2c341868906de1d1c6ec80ed019602240468d7508de39143a9c45711b11d1e4758e3086df0fc41e8870b0d0e1784341868900c6007c04181530e1a1c3c3a380ed0196023446888ed0f9e0dbc05b47478816007c04180650e1a1c2c38787471c9e374c05b83410f9e0f164688c13089a11441e284288e8f1c342cd8e3f11c2492a1e8c3f10106054c38783d107160dfc17a83150ea623943a380f8983b020c60e829b016e1d9c3b5889711221e743c092a91ac9307660e8da1242e1e82472c48f1cae36ac6ee859b25522f140e2475387a20fc40a9870f06fe0c5417a838b01061c342058c3b01f21d4c472848b1c720a6c05b876b112220243c092111ca546861d292c29ca70fcc00883a5027e36b271cc3f102a61c3c1bf831505ea0e2c1c38dd31c2e368407b92a923c21df40bd817f112e35bc3a7929b00e609046f448e591aa38823a9c40b003e020c35c86c30ad61d4c285829b016e1d9c3b5889711221e7440488e509ee35965518d9a91cb1c3438588e49877102c1e883f102a61c3c1bf831505ea0e2c1c3848f1876378471d8daf01ee4aa48f0877d02f605fc44b8d7d0e9e4a6c03982411bf530ee36183d107e2054c387837f062a1ae4247850b0716007c041870d0e161d4c61d80b70fd2096c67c8ce70ae6332a3f4c70d0e1e1fa461c4c3b891a0f441f881530e1e0dfc18a876b11221e0461d8dad01ee29ea61dc76b112220243b488991026102c1e883f102a61c3c1bf8315017e030c031801f01061c2c1d2921d07e610e42f084f708a6115c34092d11aca2b8615980a88ea71b0c35c850b0e1a374c6d0859b09ee33121e8c3d11c861d4c1e8801f0e1a1c44385870f1cb638741a08c351872197434c8c36909700e403643d18ea62ad400f8083016e0f443b488991026212c7248e4d091639141d2924890970fc43a98ab5010602dc3b6887d0fea1dac44888090ed222643c583d100c6007c425834102c2004496a484b9c42122c3b5889110124b8470f43d188161d4c1f88063003e020c0a980b70ece1dac44b88910e9e20241e88e4d15c2212c71a8c3b0bc2087c0ea8df1007609040374c3b816e1dac44888090ece225c3a7840b0cc7198c8de4ae18ad61c3435c870b0d86142c6d384f711cb332c1fc8667199d0f4604180b70ed222643c5856b0922102c06183f100c6007c386870b0e1e23941a08c3925b6304c0af81610e4e394c0bd80f101ea0e9c6cb844f00b60f4409448e5a3ba0fc2425c06306160874111802d0bc2053c27583f88ea7007c386870f091e1d4c3c9ce431c3a10f472b4753891e020c71c80b71876020c71c80b711ca102c24683f100c6007c0a987530532391471a83a51c9609348d08897100a1e2440883f3087e13ac27b825b1b4e058407881488ea7020c71c80b7003e2394205848d0e1a1c2c70c8e1f1c2e0e948d686810d12388c126875300e61d3c44b880515c11d4e04184a7104e20b441188910ff2225c3a98793109601bc2be800306de0582475c59b11d546b620585e1243a388c402824d112e46863a780729c732394205848d091e007c041870b0ece1da43e78897113217843a788230f161a0434484a71c7239247108e3b1cce0d041268161000601ba71cc48d0ed62244404840b003e1c3471c8e651c8a392c71a83a5049a2b8657083f29ccb007c386870f26060d042b98c389c731234205801f0e1a386470b8e232606093457048e5891a123c04188e51c7202dc1c98e4f9bb20a646e94e3991ca0fc420580630f9e1784111830b072637646f08d9b09ee4c0a472c01f0106239405b88eb0b3630ee72482991c4123ae386870b0e1e30bc6768ce704b60dbc70c48e587e2102c031870b0ece1dac44b889110461e043e785e10d02088c34482f5061638fc61d47cf8ed62244404876911321e2c90e91bd259a39121f8c15307e21c0e23a84792342226a1f8c8e507e2054c1c5801f0e1a1c2c8d087031ba2383c2cd8ced19ce23846fa868319d2197407c470382a60e1c1b4801f0d621c3435c870b0f9e39343418df50e0623b439588ea9baf1d9c3b5889711221d3c3d68dd691cb38e41f888e501f2382c3878153070e0dfc17a8083053e02dc3b3876b112e22443a787ad1c6e375e11a806b000a08423e7c29f010602dc3b588910f5a375c72787cf1c41375e0a9870f06fe0bd41c3838b1bae08d48d64e4f81060a7c05b8767112e1e745514e398d72239436085fd07e203e41c5801f1c7238f42458e0d074a393c14d8e009c9f0fc447280f9003e020c05b87691132204c9834e3d9ba21c343858e0f0b3633b4673866719c938e60a983f10e1e0dfc17a838701060a7c2f48da5047208d471e4da5a5ca02da472c3f10716123c1c3801f0e1a239472b8e0b1bba) (q (ReplayFast.packedGroup 6 0x1d2446ac5e71b9510de06d801f02a61c54389870d0e1e10dc6e0808b238a05e401080fd10ca007c9418dc1117a1fbc23a848d091e391472488d51c85221e04591c502f2008407e886591c2032a21bc0db086e007c0a987150e261c343878865110e371404591c502f2473c07e88e0910f036c21b8bdc90cb1c2c06d84370d061a2434385e1110e0a64042801f0e1a11e420592df016e21943b3876b112e2244411880923ae128c6e48e5d08a6022c2264437891e123423a80c70186221c14c8085016e1dac4488781086e23b449cc01f02a61c343878dc5117e05e46d5802d01e2476a476c01f02a61c3438788651b8e397445f81791b5a03c453d4437910e021414c8475016e1da444c873b091a030c4748085003e1fbc0a9870d0e1e37147058e5502f2074c21b80f101fa005401c8d9091d3007c247848d08ea030c0a9870d0e1e21946e38e5d1c1a239e45f81791b5a03c4472c2fd248d221e00f81530e2a1c4c386870f01b6221c6dd8703011647140bc80fd11b2473c470c0e701da069246cc01f1b7622fc6d0870d0e1e022c0a9817901fa362c01c87ef091a123c70f8e211c3a235621b88d1881613dc463c06d07e623068ec874e910f2f7406d848d1c02387470f829d08ea219600f87ef08661f3e043840b0e161d2405b85e10ece1a0444b868911a51d2604387492439007e06d801e87e33824726870d0d821ae438585fd1c8617a467843d18e1a1c3c4bd4331a4de384a00fc01f08f211f444d92691cb50aae1a082fd17a5007e155833107a2007c103928f23cd007e1f882ab1c860cc438883d10d3a0aac00f870d0e1e396c70e8691068230da3c9c70d0d221c9c67d43f186620aac71543d185560cc404181530e1e0f441bf82f51c560fc418383151c6e36ac6ce8e1c87e30cc471581530e1e0dfc17a80831c1608c414880b7251638721e8c2ab0662007c386870f1bde123c3c94309910e2192155c331003e1c3436086b90e221c2c1e8869d0556081c8f385fd07e20c2470185e916f633c2155c3d1156a007c19887110d3a1f3c155840b01061c3438580b70ece1da444b88991046204c4608e4d1c321a448d088e909464ac472248c187a22ad404180b70ed222643dc878b0ece225c3a7801f06621c4434e87cf0556102c0a988c706822302463c70d1c4a1a4467d87270b1a38821f8c69106110f461988def0557007c19882ab07a2081c388869d0f9e2ad420580830e1a02dc3b387690ed6225c44c88910e9e208c3c587b910120fc446083411c9a1a448c78cfa9183007c041870d0e1e058461b8003001e01bc153825e8f9f1c34385870f257638cc61a8c390cba30da1f8c7110d3a1c343858e191c2a38943488cfb19ee1c9c3338e21243a4bd21e8c48d091e0aac2058331003e054c38686b90e161c3c36183d106fe0bd418383150a161f3c1f8828f0fca332c12d8c2287e3102c1988083016e1dac44888090f02394c3f283f11c76484c6d743f187e24b2a3f2ce2f09ee368a3e7ce211c3e36841d2893909ee1e1c40783f287a3123419880830e221c2c3e788c307a11f3e246833101061c443858e191c2a0a4c1e8c0b70f9e17845ac43098e1a1c2c67d8cf70cce33ca155c33105560de4388869d003e020c0a9870d0e1e02dc184876b11221eb41e8837f23ce0bd49488e0324e21a44703824715bd0f4619882ab06f20c2404180b70d721b042fe87110d3a102c00f83d111821f947078e091c26122c1a08c4124aa30fa460c6b90d8217f4386870f1c064aec71985e918650f461988379003e0f443f28e0906de384a3f2c083016e1da444c878b0ece225c3a7801f02a208c4984806f0bd2000c72692bf02c10f46714836f1c650de63c292dd23cd0c26198815108160aac9198e248557123c198808302a61c3c155837f05ea0c247078e2f04620a4405b928b07a10c261988379061210fe89a82971c050c261bc81530e1e0aac1bf82f5091a102c1988083016e1dac44888090f5a0c241f88e511c190fc604180b70ed6224440487691132204c205801f074a487421f83f30bc213ac49482590fd10c260a9870f06fe0bd47018e2d242a0e9411a83f31c4e13dc1848da286f3102c198808306f10f4620583798e1638547008291046202dc98491870ecd0aae2478331003e1c3438782ab1c1e38bc72482311c420d0455942ab88160de415543c58b32129a1bcc48d017e030c205833101061c2c46180b70ece1f3c44b85e110461a0434484a7094639942298e091c8a38a422b8455046248946ba8c251c810aae24680bf0662007c04181530e16385470c8e01052608c405b93090ece1da498185e1112e226427584f70d021d3c3e3878b1b421a2403782ab25f600dc01c82671ade1f946c5433182a61c0c198436f8e1a1c3c1a0872718710cc61e8836f06f20dbc19883f102a61c3c1bf831505ea0e2c1b483d1003e1c343858c1d1c9a1a0c6ee8df50b3623821b7c33102a60f4400f870d081638e41b783c50b1a23521e2c38702a61c34385868325be37d471d8e67049a23021b7c331081638e41f881530e1e0dfc18a82f507160da41e8801f0e1a1ae438586c30ad630742858e4d0fd21a0c6fa82b311ce0964463433187a20dbc1988379a5be395a198c08306de2d5405b8767112e208c1bc83311c850de61e883f100c6007c0a9870d0e1e) (ReplayFast.packedGroup 6 0x228a248c0630ea511361b8843111c21c34387808b02a605e407e80f1005a0cc421b88bf003e1fbc3d792b7010e113423b80b6889b007c3f780630ed622443c0844d0c622adc943444d8ece225c3a78d97007201ac1258e6a88630cc41b885770f0a124421b88bf08621134715443186e21e142bb84910e1a1c3c045815302f203c445f88ed086115de1b8833111c210dc470870d0e1e022c0a9817901fa4adc8d287450aee387c6c987cf810a00e46914577a56e021c05b8767112e1e743a7801f0fde1c34387808b02a605e407e91c502f615dc9788631037e23423a2c8e10e1a1c3c045815302f203c445f91a5003e1fbc3e78087016e1dac448878106ea22f43188745027122f653d8e2086eb0dd46d947cf9c3e36b472e808509ee05623d7ce2d1c2a18c47194783a46e36aa226ce0d1b5a08c491b443782a6035c06c91d517050dc61b883311bdd0dc619881530e1a1c3c06180c708ea036c21b88bf02f200b407880fd0e920dc47158e551b56364404380b70ece1dac44b88910e9e1e0493a8137156e382a1b8c3310e1e030c3868153086e05e4016874901fa031c226821f0bc20dc23a4c8c31bfa38522bbc0db1b1600e46ca444d8e1e030c3868153066210dc0bc80fd01e222fc06d8475241e15dc04280b70ece225c3a7844d1c5a383493a8d92889b0e9423a8331241e007c24780db0e1e030c3868153086e05e445f80f101fa15dc04280b70ed6224440486b90d86142c3f7871508160dc447487cf07e6178422b87e512520e6412c91e50fd235f221bc01f01b611d405f80c31b7a371c6e28293010e1f3c3a4845308aa115c2f08dc31ace015c054826712510cc600f87ef02a61c34385870f086e0cc46e08e4d011605e445e802f089a021414d86311c8a1144721847501b6348a226ce19066310dc0a987130e1a1c4438583310f06221c470808d089a114491f91ce8f07239c1988153110e1242218cdb31c4a384c17e84310f0621f43d78b35047239aa476c70d0e1e022c0a9817901e222fc00f87ef010e120c3188e011b420bf409b878310fa1db405b80d7019e374c8f28d6e91cf0cc438681530b1a1ae421b86c10bfa1e14198801f02a61c3438588e7011a1144017839f074e46246e18dcd1b92493c20284870e4e0fd447c880911221dac96348e7886e1e141988153110e036c8d2801f1b9a36e46e385e90e91221e38a87130e1a1c3c44348e1803e4b12331cda123c2374a198c475018e030c21b81530e1a1c3c06d83310cc64adc24888bf02f200b40788e1d1b5602143dbc0b70ea708743b582f51bd5198e19884370f0a036c23a80c302a61c343878491117e05e40788e1d1c1636ac04282fd23f910c66d984311c2515de23a8e1f1c02368404382fd016e48049434491803e3712198c0c7018610dc0a9870d0e1e15dc0bc802d01fa4adc04d821f0bc20cc424583718816036c23a87491c3e364c042803913910cc621b8577117e026c063870d0e1e030c0a98179005a087c10e82f50bc24adc20580db08ea0cc41b88085016e1d9c3b5889711221d3c40486628663124438780c30e1a054c2bb8179256e03c445f80db08ea0cc404280b70ece1dac44b8891104620243c08c47026e36ba198c70f01861c340a9857702f222fc078919d1c41026e38780c30e1a054c0bc80f1117e1b1435c83250136122c19843758c623682198d2b701b611d400f87ef06ea219404280b70ed622443c083310bd236cc218c2fd026d0dd635c86c10bfa036c23a87491cc2383470f8dad03a60214218409b917e1b1435c83250d8217f4387870b01861c340a98179256e03c401791c502f6102c06d8475003e1fbc36184910a16113c229875306ea0dc404280b70ece225c3ad8823094612842cd87e904b2026c3db865b11a337948f28d7e8f6f1c3467a857319911d4e35c86c10bfa4adc7348e211c1e36bc04285e903a610c617e87b718190dd695b840b01b6007c3f7875310ca021405b87670ed6225c448882310121284218856d1b660dd470948659c4a17a470047538d721b042fe92b701b62194042875290cb38947008da10e4e0bf4606457781b611d400f87ef1b9a0a8422085770916372405b87270ece1dac3b68897112221f4411880910a210c49694753816e1d9c3b588971122208c4048c46886f007c0a987150e261c3438780db086e370404591c502f2008407e8865003e4a0c6e088bd08ea12342478e451c92390c1d288d0886f238421b801f0ea623b438588e70d0523b64708bdc8ea71c4c3868711011602240468d6708de1d4c6e348e780c6054c8b148e191c2007c23a80c70186036c0a9870d0e1e38746e28085053222fc0bc80b71b5603c43b588910f0204dc49c82fd1c15238600f848f091a11d4061843701b6054c38686b90e1e1b0c4708e1f1b8e39740428299117e05e46d6850b01e213dc6678c2306da49aa470c8e1091e11d406380c301b6054c386870f11ce22fc0bc802d01e2087c2f0921d0e92202c14c887d1c4236843c18a7a91cf007c23a80bf0186036c3858dbb05321f3c3a4845308aa115c2f08dc31ace1a0402b8ae091c3007c247848d08ea030c06d81530e1a1c3c4708e0d1c3e371c72e829d010a239a470c48f08ea238445f92ff074a021c20580db0e9202dc3b588911012367c1f948e1803e11d406d8db9053a))) (q (ReplayFast.packedGroup 6 0x21944664207840e110412d42a5917635ba12dcdd31c3e38942418191231a3894241801f1a9603ac3b58891101238741d2886507ea0ff41ff8e1b00ff014403f420780c22f7470f8477003e352c0c88441091e081c05b80d51ade095602591b8840f387c70e83a51b76388429e8477003e352c22087691132204c21c845508ae386c6b78051237106460c88299052e38220c8d2fd1c31054e2478475088202dc3b387690ed61db444b8899112221f4411878b0f5a1fd40a9848f017e018400f819105ea081c12a8d42840f02fc030801f040e354412ac0750032051a103c0bf00c2007c0a380191bb601d439e4191891e11d405f8061040e481c6dc8dc903223712103c48f08ea02fc0308e091c92390c0c8c01f0e16074c10c85e10bce1a043448de31c7e35741fe807c82a71db443e88510ed222643c584751c32387c6dd8e211ba614f42cd857b09d64bea059c87d0ef1026e2478bdc803f026c05980db0322007c2268206803f026c05980db0322054c387837f062a0bd4046870d0716007c8e28179087e221c0bd80f1091a198c14d80f8803f054c059809b01b606441c5870f06fe0c5417a80630e16023400f87ef1b8a11046dd8d990e06102c12a80b70536096c6e684a522c61a0a12ac7670ed6225c448874f0f02480c0364191816602340a9870d0e161c3c0c8825502f200bc2288475091a0de41b842558166064404d801f1b7237146de8231052210c407c84870bd2379a0c8c09b003e054c36286b90e1e0dfc1c382f5064204cc45f927f1b72371411a840b00e61d3c44b87a9066247e2059c0db013606440a9870f06fe0c5418380630e2a1c3421b80b50aee022c8e28a8d02f6197c103839d23ca07248df80cb01660a3c11d88d9054a248a059c0b3003e1fbc6c68e151ae238ac01c825508164ab232fc70d0e1e15dc045815302f203c48e2817b01362a341bf82f5003e1fbc38a87130716198c0d2825b04aa24d405182b312ee260c24d897c8aef1c3c04d8153003e1fbc38588e11b760a3c12d82551b7a0e2c25286831bea0acc46244a59b6a366435c870f0d86123c6e4850b1b0a371221bc09b0322054c387837f060e018c38a870d086e022c8e2817901e210fc1ce81c9019611d425280b7010a021c70f44a58136054c387837f05ea1d9c3b5889711221d3c3c081370136054c387837f062a0c1c00f80652502368c8d791e2887f1c34387808b02a605e4078802d238a05ec04d837f062a0bd4031838b110e198c05f8475010a472405b87531b3510de04d819102a61c3c1bf8315060e0bd400f8dc7088236fc6cc84371b7a484c23f8dc4886f054c04d870f06fe0bd400f870d071636d423b80b70ece1dac44b88910f3a1e040e2813d0b364a820c8c09b0d8a1ae40c8843f117e10dc248cb79070e0c8221fc0d901ae026c00f92991b69064604d81530e1a1b1435c870f03220dfc17a8491011622fc8e2817924ae0c840bd80f1070e10fc3314491803e36e4198c2971b75064619881910136007c3f780650e1e124407c87af090e120c93686690cbe19ac70e8231157a09645bb4491866211d40c88dee86630cc41b8c70d0e1e022c0a9817901e247140bd88bf01360dfc92b82f50cc6021405b87670ed6225c448879d0f0206fc09b8d9a8663064400f8dbd1b8e36e4198847509024b7c6e443318462007c6e380870136054c38780b70ed636ec44887ad24a20dfa0c8c09b003e054c36286b90e1e0dfc1c382f5064204cc45f927f1b8e36e40438dd70e0602da04dc01f02a61c34385870f0662026c6e08e29011605e421b802f03223914228844f1c8611d424684531c322ad472680850f0602da0c8c01f01364a0c6e0870d0e1e022c0a9817901e200840168331086e021c0c88e090e921edc112c47f1c850646198809b1c52007c9418dc10e1a1c3c045815302f203f46c7843724ea1d3c44b877d0ece0a4404380f1016e04e423a848109d61644724409b86620dc404d80630e921134385870d011a007c0a986b90e221c3c36181911cb638ac6e28e1d01b222fc0bc8085005e114422784750916114c05b869d1cae142c3b386910f261c9c44b8cdf104615b425241918e161c3404681530d721c3c3618577092247140bc8437005e03f4228844f08ea122c229850b03221d143c180b7010a02046d08e211ade479411247838ece225c411840b0edf1a4425147459c4a1f3c6cb419182f6007c3f78e2f1b461f946c68e151c661c9c0c88039010a102c12c92ad16b6028c6b84491803e054c3868dbd1b3211046e680d9090e02dc3b3876b0ede225c44888531046202443f849123fe0e7c1d38dc3080a0fcc27584f70b2237222bbc01f02a622fc6de84411b9a036424380b70ece1dac3b788971122214c411880910fe12448ff802f073e0e9c6e184052329124600f8dcd090e36f406c871109161a746e48c2d0f2511362468dee81370cc4907801f013638ac6e28e0b01b222fc118878281370cc41b8920f08621c2c386808d02a61c3c2268179005e026c228444da41e10c400f8dcd1b7a36e4927848701b208c46f34431803e054c24691ff005e0e9c8c48dc31b7a37146dc8dbb007a101406c823100de1d3c44b87a911aa487a1b8c37108622384386870f0116054c0bc80f1005a0cc421b88bf256e15dc2268dad1c3e021424880b708ea) (q (ReplayFast.packedGroup 6 0x19a60d68aba8cbf3824724853d1c52007c6a883f11be2089c7148df10e2a1c343888e19050a09a4543415f810601dc907815f06ea197c7068e2d1cc211f40708691016e1d9c44b87c71c5a007c6ab82af07e2089c6fb465f80ee057c1ba8083241e197c388869d0cd219ac1f8805f0106095469691f68cd7007c385870f1a960d0431892088cd31c4434e86c10d721c2c38787af2576310c2fe8b7c8cbf007c6af8e3307e211dc0708dff0cbe09a4712466384de034c8cd465f9c2637fc113919a8aef18c473444a5a41a1ce221fc34101061ee45bf825f04d635fa0afc70b02be032434180772295057e03b920f0106007c0af8d571c1a387c0e9834125ce10fc24ace1f1c5a35ec13580d304be1ee444c8769016e11e472a44318eda02da0afc07702be0dd46bb843088db11dc933445188662c82218c431087f012c893443d8096017c8dc44318e2a1c4c388828908de10f41a0843f0e2a1c44144870d0e1e35c46be853d08622c9221fc70d0e1e115c5908c1904d614f4717443d8e2a1c44144870d1c2a35bc710853d08ae2ce4218cd2d07e3013c893437580ee4b9a0afd20f0106007c6a48d4b1a9a038423b834103a602dc3b488990f161ee412f826704d609a469e8d47011201540af877501ca34fc05280f502f6056a0afc3410e1a2aec12d407780ee057c6e092c51b8e11dc064870b0d0e17846e58db9003e350c1f880d506ea359a1f8c29d003e350c6f3822d1b6e0f46027915486eb012c8aa437193021ce2198c0c90e161a0c0e382b325b1096e00f870d0e1e1cf46ad8d450323166c617415f80ee03245ee815f1c8a39340c886b91c1203245ee8e4d1c8617a400f8d510d8217f438a87130e161c3c1f88c3d0a7a055c7248a6f035a26040cf41918c6238620afc6b900ee03245ee86c10bfa1b14387815f1c1a398492a833101922f7473081b71cba1c9c95e88d682bf01dc0648bdd0d721b140af832506e21ae436085fd0e161c3c0c8825b1c16380470883410c6230a21b8c6b90d8217f43878e131b66396c17e8e6b0bce4afc5eb4331864a36b417e92bd17ad096e17e8331068236820c8c70b0e1e06441a092ee82bf01dc0648bdd036e057c12d8e2086df005439f875e8557008c103c01b00e9054e920809880ef081c0a992c50d72007c360870b0e1e17f403b8d511c8a38247218e4d00be03ac2f4863106e20fc203bc6b902a61b042fe8207258a1b1403b83250e1e0d041558e0d1b5a398492a82fd17ad0aae1038153258a1b1435c8077064a0aaa198c70b0e1e0bf46d58db306ea1faa155c34105560cc45bf8e1286630bf46d58db306ea17a424a42ab8d721b042fe870b0e1e2f645eb86311c264be472d420782a61b1435c8077064a38647008da105fa064671286c10d7238742fe88650e4630320a9c6c50d7201dc19281531b8236e46cc82fd0d721b0c04d8dc50a16372427b872517e5054e03b81530d8a1ae4192819108821c343618bdd013611d42858207055639147048e431c92369c1d284f70a7a2fbc17d8e3515aa083c1fd8db1072610da155c6c30d72026c2858bdd0e1e0d0415583d11b520cc47068e551cba0bf427b8bd086631b0c35c850b0e261c44385870f1b5214f47078e5705fa2f645e8843309e22f34731846f08da012c89142ab8d861ae42858475066236a415580f71c1a395472e844d11c90cc6386870f17a61fa470782fd1b5d0aae23a853d1b52383c6f080f705fa037c8fe42078d8a1ae4192801f0e1a1c3c6a48d411aa21cf415541538d8a1ae41928e191c3e38046d082fd1b421c3435c86c3013638742858e2109ee14f45f74077840e054c96280770d721b042fe833101d60184385870f06de39147048e431c9a238c2f4863106e330f40ab8a6f247601d21b7c70d06820dbc73088d70e4e163472e436f8e1a16340afc3410e161c3c0af8631188a1c9c555415f8d721b042fe8e5b1cd214f41b7407782a6081c03b8371066101de103815300ee391473083410e46235a03bc6b902a61b042208207066217f423a80bf03221c2c387815f1c12390c21b8e4d074a17a405b86310ed60fc461e889102ae202453783f507fa01da0afc475017e1c34385870f068210c461a86311bca037c05b876911321e2c3dc87cd02bd10c61a08b7f08ea02fc0308e131bca074c06f80b70ed222643c587b904be099413384332306056c00180f5248a365c6bf805323710dbe386870f06820dbc9808c328663007c36086b90e161c3c6a48d511aae357c1a086310bfa1fac6aa415397ba054c030801f0d8a1ae419884311a850cc62478153040e1b1435c870f087a0cc47248e0f06820e4c18e8e3b05ee257a21ec061003e1b1435c8d5708630e4c18e843f028d0cc623a8153040e01840c88441086222643b488070f56213405b8331087910fe00c918a887b14f423a8061003e1c343878d491aa235540e98341074a30e421e857b09d6053417a82190bce357221ec573087d10c629e847500c2204c21e84311c860e9421c845704aa35d221ec53d003e1c34387843d1aa1054e0c884511b6a037c0a98bdc88a32f741038191091e054c21b844d0862037c6f0444d81be377a21fc49f07e510de06f8dd8886314f4386870f08790de600f80df1a89081e103801f1a960dc60308331a31648ec894425b9c4a1b0435c8e1d0bfa) (ReplayFast.packedGroup 6 0x8741c9831e82bf05540318077003e05d40af8d5082eb1c541cb815500c601dc0a88175068a087400d802d231202f403a815500ee007c6ab8d4b040e18c46af417582aa018c03b817502bf03ac0af425b8aee3882112c02f07d505d60aa8077003e355c1038d5f003e352c2418299010e0de405b876d10fa1fd43b488990e760a6400f808705ea022c386870f06660ddc3938d5b036605e40ba8d5501e203f46a383a51a7e07440228014840f021c031808b0e1a1c2c38783750bc21a1c10f80c9005a05e20aac70d0e1e01dc0458155034e05e400c802101da22fc36286b9064a007c10380751aa1081e386870f0116069c0bc8019004203b48f28151068a22fc03a801f0e261c343888d491aae350417e8969086611bc4b1415580ee055400f82071aa1055603b8155040f03ac02f815f81161c54389870d0e1e01d445d8019009a1f8a0aac8bf003e35246ab8d41053a0bf40a9c087003e0de423b80b70ed622443d681530432074c6a54153803e35742f38d5480ef01dc0aa8dc71b8a11fc0af92e71b7a370400f8d4301d236ec14c844100c60fc403a8db7006a012c02882691ace370c069845902a5057e0aa8dc700ee4b146e283a508fe37046dd8299003e350c220806301d6372c204815f089a36d20afc70b01be02dc3b3876b112e2244411880907ea178434086870d12123c71f8dc882ab055403b815f040e38a400f8d5101d2386472280630e2a1c4c38883f100ea37c4142804d009648ec02882691b1e35d41128e40840f007c6a880e900c611320aac15f02aa03a412d834100ee081c3a480630e2a1c4438783f100ea0a1400d804d009648ec12f82a505ea481c3f8889905b638b46c98d7b1a5a060450342db96fe38cc6ff81d1087d0a9603186c10d7217cc110425f82aa01dc031815f01d2081c38a839500ea012c026801b00fa0ff41f8825b06821d24220821f043a178417a830b2416481c3f987f70fea2244429887d10121e443de92cf04be37dc0e8849484bf2d7c240853d07ea1ec20aac25b0682081c0af82a500ee1c541ca81550036097a152c01f1a9a355c3888d5f0d3a19aa12fc25f01ca022400f8d4d00c61c5438687110e1e05540ea8d47050a09a40528b25038e44b439e4155803e3554031870d0d721c3c361821d0616482c6a0873d1ab6142c0aa425f803e35346ab87150e261c34388870b0e1e0a2469e826b16562c94237845084b7081c03b806302be007c6a580e91c3e385438a87130e220fc403a8285009a012c91d80511b1635bc6968e1b044b11c40c084591411081e0af807700c61c5438880ed044a097c16d82a504b603b403186c50d720ae41038393086d0b6e00f8d5716fe357a12fc15f01da01dc031801f1a9622ec03b8d6f003e352c70f815f0e2a1c4c35886c50e220e4c70b82a51bd20bb4103804d247601446c58e1b08e2060416d8459142d08960af80ed00ee018c00f8225089a355a112c07702be03b4031822504be113645d839301da018c38a86c50d721c44152828b0572081c21bc01b002e087410f831f252e0cc60d480ca854b018c8d5425f8682097c1a08089003e03b4386870f0662473c247873d12f5097e00f80ed0e261c34388870f1a7a11bc22b88cf18321cf40d6848f239d089603b815f003e1c4c3888d4b044a0134027804b2476232c0288d8b1bd211bc6b78e1b08ae060471185c71489089600f8d4b040f03b48f9415f8e2a0e64103807702be007c12f8d50840f081c00f8d5700ee057c12f420780ee057c12f801f1abe2dfc6a5415f82be01dc031801f0e16123c34186870d1217841038d511c8a376411284371c86392c07583a508120fd440288971046129c251859f08aa391c1528e40840f1c2c0af848f0d0e1784220870d040e387c2268e551cbe0a6423c8409016e1dac448880924220fe2152c051223d081e03b847708821c2c0af848f0d061a1c2f083750d12018c15282070cc619a606f80d51ad1198e07588ba840f0a640758063016e1db443e87f5240e0bd4103821c854b03ac0318dd3244e388c70e80df08120e941fa8805112e208c251845705490dd600f8d4b06f235546ae829908ee0e941b9c409245d057e03b844102be3914724853d1c92120400f8d5101d6376403184371c8623ac1d280b70ed22264409843908aa3904028807482bf01dc0af8e1f0682007c6ab80eb1cba377c031870f0b3601d4026804b24761ce451b425f81d6018c36086b90be6081c10f41918e9609920afc07702be0dd41b9825f03210dd614c8e4f1c4214f4475437388fe226a12fc0eb00c6037c06a927a83230f4422083750d121b0435887110bb202dc3b6887d0fea1dac44888090ed222643dc878b0ece225c411870d0e1e06441b9853d04be2acc3a38ada86e7018c7108e6706822d7c1b985e11cae10241fa425f8e1a1c3c29e86630682074412f81e71861198e3868dd31c46166c71f861d19c50646386870f1bd237ec6e783410a7a06421bac71507a203ac03187110572096e45d828a82bf007c6a5834104b501de0af837500ee4b14386866880ef0dd40af8dc7010e01dc6e08db9241e36f46e48d89003e350c02f83f11b6e089c33182551acd197e2f08de682bf01dc041815f1c8a382471483750cbe39348a680e10d22007c6a883f11be2089c148922504d2386232fc70d0cbe)))) (q (q (ReplayFast.packedGroup 6 0x457c2eb47af8f5e1d9a41ad2b500d906660cc819b0e3d20b61d583a90d99207e02a828108d602a213fc28104fd207603591a72551205e3ef87d290270134892481186c20682404c32302912016027912486471bc418e431b86361afc1914803842e1ede91583f4896b018c3db44b3896612d207cc29901f11ffe04292a68ff7036c97547f988f638fa3fbc293055d1a3e14e868e8feb120490c443581ea10d23f9c08125591fc602c914e8fdf11e48de47eb8102497a39ec01f0e791fa620f914282b7020c0ad40998102026204ec08101390986042826082bb020c0ae41618106058204ac081012910ee043843a8873021c21c40978102025a132c08504c9098e042826284b71b3c12d47e580c248323f1c89310851f7644988668f9f224c42e47cd912220fa3bbc8910eed1cde44b87368f8b225c43c47bd912e20423dcc7fb0fb91e6e3fd879a8f63215c42447af90ae20ea3d6c85710691ea642b881e8f33215c3cc47a7910621ca3d1c88310d11e4e441881c8f1f220c42f4743913a1d0a3c5c89d10dd1e263fc88808f0b1fe442a47838ff221023c0c7f910591df63fc88028ef3214c43f477190a621b23b6c87d0f451cee44c873a8ed722643ff476991321e9a356c88f0d591d9e44686ac8ebb222c3564743910a1ab200ac74300291cee39d80148e6f1cdc00a47078d9e1c1a224c08d089102b604480ac8153022405445d98da21762178c6d505e10876031821c88970234225444f811a113a31fc70b0c7d08860318220843f018c10f422380c6088a1a6c70f0699138e36984e28aab1c342aa46418e1619022abc70d0aad156638685588aa71c342a9414780c2051a0a6c0610299053e030814e80fb017c03e40a78112029a052c089014902ae04480aa829701840a5414980c205222ebc6d10bad177e36885de8bb71b442ed45dd8da21772274c6d309d1139636984e489c31b4c27044e78da6139a321c70b0c8501e602f807885df1b5417742f38daa0bca176c6d505d91c16367870486a71c3c1a9434b8e1e0d2a3a9c08b220905ce045817282e3022c0b84177811605da2adc70d0ab501d621780748e971b9c8b447498daa44e23a3c04f22311d1602891228e7f007c6af4703803e356a380c01f1ab11ac600f8d568cd7007c6aa4669803e354a331c01f1a9d197e00f8d4c8b7b007c6a54577803e3522252c01f1a8d125600f8d408923007c69f446d803e34f2228c01f1a85113600f8d50887f007c6ae427f84fe1c7a12ac06104a910de0d4837980c246d21bbc08301ea05f40ad43758b7a00ca1b8c6490e3d0c963ec831f91061f1216dc6450d410a96329871e833b0d840ce425b8a5a096a12fc4cd12c9096e374870081f302141a080f902b50956025918a840f2f140df415f85fa4aa20aac735038903e607c826482a716342c784bf0ab103e64f5878e816f214c3fb409b85f62fe203ac0770d8a1ae403a88bf092101d603a809b016e01dc387837f0e1a1c2c5fb81b907162b740a980f9230233c41078e3c816f026c4ab80770e1e01d41bf81b503720e1c3858da90a7a383c71d82fb12e1026e03b838b00ea0e1c387837f036a026c05b804b16c646e20a9c0770e1e35b41bf40b780ee1c3c03a837f037203241c3838b0e1602dc6dc8db51b9236ec9628d671b7e0a5c6c48dcb0d0e034411b865e816f01d438a871300ee0e2c0d080b7070e1c3c1bf81b501360324386870b02a618c48f3868305660dc451a82591415054e1528dd2816f01dc387837f037206d41c383690e261c442198da90a7a360c7078e3b1afa0bec0bf846f1449026e00f8d411a9e352417d815480eb054c07580770d721b141038321036a46ec1c587150e261b0438580b7034201d40af809b0bfa03e490687391172255c38a8713034203ac38687110e16483439c8a5b14ee4acc8978a7482bf1c54389838b034203ac8dd870b241a057c39c88b882bf0e2c4ab87150e26068407581b52376021c386870b241a1ce452d853d1c1e37847108d7d052e03448e440b780ee46ec12a407580ee1ae41c587150e261c343608711034201d404d85fd01f24b143188e011ba635bc70e817f0bd22964219846f148d01d638a871300ee0e2c0d0815301d6081c8dd871100ea36d46e48d6708de166c22b84a5148501d638a871300ee0e2c0d0815301d6081c8dd870d00ea02dc0af8de0816f1c5438981a101d61c3405b815f8a7a129445b40b781861c2c710825b04be35f203ac0770716054c07586b90d8a081c19081b52376021c065847500ea37446f08dd31ad20a5c29e86691bba02dc22b83a50ee210e43fc881680eb01dc0a986b90d8a081c19081b5237601d403b82072376054c07587150e260e2c0d0870d0e221c3c152920d0e7228d412c815f14150a963868e011c2e35bc0bf89fd046e388a03ac0eb019611d4043853d0866383c7108d7d052e0344922803500e9054e00f8d4900ee0e2c17a815284bf1a0c0bf82b3116a22ca103c38700ed05e644b878882bf0f441454155803e35240a9cd4b052e054a03bc15500ee022c00f870d0e1e057c0d38179004200648c58d571aa2021c0d391c5031605ec8f2801f1a9a4a1469e8d3f052600fc0ba80950eba22643b4846c82eb007c1358d4a82bf1c541cc815582aa018c03b88bf01161c3436286b90e1e057c0d38179005a) (q (ReplayFast.packedGroup 6 0x229e453872f1159376e1138ee097b30d9c5ec4dd984663aca6ebc3550731374e7d08faf04963a126e8c5610e3d2d7e7e38e8b04723ec23d7c231045641223b4c65503ee2d7c176462b8b5e17e210ac6e10f5e45ea0f6c1cf100e20343b48a850ee207b410a832b0c55373e8928dcd803608726e5c7551016102c91e4dc9a472084a6e3c3a108020fca6e2c29f0425370e09681271b8315942704da9809636a26dfc051233d36f605f86869b77118c3ffc3a708911e4607a818102b91d8e14a80d3246915362a691848ec3077410e415b868209ac3b0815b0006003c3b147618f2247ac3df87610ffe001404a4db984920aba6dac35b221136ce29e81608ec70a3c3b14db181ee04fa6d7c4c1075e1b326d6c297043136ae02d83e707d613742154da981c601e26d3c48d0c7a0ebc2254da38f4e18d26d0c7a7108d2f763c587d2912b0d545ee46fd8fa61ee43a188950b8a1bf26cfc953121e04444d34d9d9f523eac2788f7e8f2b24cc0498900830b1e540c24d9b8e1e0d5438f4d998de21b326cbc04d00f53656297917e8d4b169c2e446a38d461a946a64d93897e142a6c8c6a70996173a6c7c71b0e3206840cf8053015136362d785d69b171ea44304b7b8bb2175c02e8b7a9b1315bc29f4d8586ce195c05182889b070f241ec8032844b00641124d8180ae02b26bfcec3210a10148434d7da0ee422431890909af7169c5b1c5cb16c6218a6bbc0890caa07dc14548d191a201ba6bac2f9206d35ce1ae82ec9ae314b46964d6f8dce45ca6b6d0c51ffa0bec8494d698dd245ca6b3c7ad0ecd3596326871e9abf159c2374d5d9f2a3e1c0bf8f1a9ab71e3c3ec4d59857a0b7a6abcf9102fe3c4a69fc0c3018202340458d3f0b1e155a6aac5a70b95354e2198634916322ac39788b09aa314ac6a7c6e922d1351e046808b0aba351a6a6c4d11a970b7c6a4c7b9106d351e25c85589a8b1e3c2e44d4383ce2f4a4f5c47f13d52cae36a8b2a9a831eb42684d3f811a022c69ec4bf0ab11fae01b806d25561faa696c6e90e09348e0c08f4899ef469c09b4cf380ae02a2678c085051e4a4a667c1d5043d332e2f483f898e3157c0984c47849608bc8474c458356032a621c0ed188306b4065422f845e3b8411a9080987f3dbc01f8fd0845f092411782471d9d30f630c861318e1181e303860d0c0231a261dc7310e5631ea56fc4bf15bd30e62d385ce986f115c22a8f1e930711e4205898307f130d601b8457012d30ce20583f88ec709ac3b14c3180b204b23b1c0950ec64a8a617c7e7094530b6955809490bb011c42e4c2981e603dc7874c2580ba00ca611c5b90dde1b3204fc2b106be195c04f8288983b0a3c0e8826904c1306624385e307e9304e0d78103029d2fe613e8bf781ce02a25f7c397032e1c7a5eec37b059a0d2a5ecc567014606925ebc50f21492f4e2d285ca97a312ac28784d0979b16949264131897e1552095c131003204aa5e2c4b909c123e6322871e91df23e439788ee97071ae48b44b7f8f9e21c21f6c64d0d4107c62da81f10bb10f8e1f1801d07d92df602b846316f70e9c1f24b79a2d22dde35d85d896c71ee416e4b5f8d9217725acc79308b92d562ae84b909c52d3e25c84e696731b1c2ec85d700ba0ea41f24b35896e138a595c35d0e3d2c961ae82ee8f831e2c3e04b2187b61772570c56115bf05ac2aa4add87aa456a56dc5b500652b5625688451062134255ec76b10492ade2da85b300652ad625c855295670d6438f4aab8222061a543c2b30731296e2d885d894b30acc34e4347857e0d1a523d173070e1a6a522c5a70c7128d62568542944b20349168a85246a002c1094a1781123602505c01903f928262af855886130c242f6479f837e1e7c04a4a0780ae029a4fed253100d27ae1d2841113930fd44c1c8c100dd1fd627b87f5227a04fa4c0c03d01b2092c20d806e92f700f420283f5118201b24bbc04b014d257e2c184bf0aa5255e0d7810302e124e62a68752926b017410081ff0062048c1f54929817e1a142db86828ce71a2c2f1867292470be409b48ed812a23ae3cf81c091d30424163817091cf06bc0a348e581fa069c0c5817091c707fc10082c905dd238606a804308b60262449c64711010dd62df83748eeb14ec2c3439187220e4c0768775032a014c13e8279014e224c2b186d31195236638d869891af159438f48d5810a0a648e948d386ca0bb20c8c08505320d040c848d1969e084a467c2fd01e64b8c6bc48cd905a0f92465c3910e3d08460e78d73169e0842462c2c505d9230e17a8852917f11ec91148bd805a049a45dc38d0e3d22e601b841708b601b445bd2ab012d22d60db81469167192432048a38032449244ec5b10bad0cc6030833091370a6c91a48998682056a44bc1b92259224e094813101fe0bb2448c6850d0616dc320488f8b3e1282446c3a107e5222e33e80ca910f01741f2479fa4a61e7a442c82d07d1220e2478684910316c4320487f8c8a190243ec41f0b3e01cc43cd279038121ce0bc815c86870afc1a1486f88b6025a436c59f0381005609c913b002921a601883e690cf1b3c38f4865a44646ca42fd22311a52176266811490af455c0fe485585ea49aa429c33d06fd21462b1871e90932d3c6bc48438d220aba420c5e7050f0e841fa4283850e1c6c141483fa512209a41dc3d30ca6) (ReplayFast.packedGroup 6 0x2f243978bbc97a707a45e94ab39b22133a1acc3bd22b1028621380510855027e050855f15661b4404f40a186b21c3c159828505123f4c232827f23f61adc0178351069606c40b9409f8abe110c1ac870f011a451c159809f0d6a0a141448555014205bc065802304052a1e1af8a8695671c3c5594aed8c4a1834576518d811a440427084e3074e046c01950f38cce43ca8c5c5750a7d331e2b98cc6a30f00741d39186a31321c43e786a4a30f139c660c0fd024d32d6660872d0e5e32d2660ccc10e6a32e28c1d175230345ec396872b1a2d45ee8ba8d190e62346a8bac72f0e6a1ccc69d516d8dd245e428185050982130c8fd80c9028d457e39791578e6a27c2688cd111a6f1cbc39a8d36a2a31c8429f514f805e0074096514d803a080a063c4ab0fc5009601280c6946b054451a40c7818e47ea8a1c6e90a0544e63d68860a26b0ebc1d385d6a25b06bc0818172a24743fc8b68bd0a23f12343414ad58a362b546c44da19b423622879c57521e5446610e85f6a2131ba42968502a20b1b9c2f950f387de43ca87dc111122d36262568d889cab130c36647e99caa1fa2855c4ad146a45b426750938aea334a83ed12508514126357871ea0770acc3505037834e0e627e9c48d0d390d1e1a3917523313f3e1958d589f933f247e987271f9d403615e900b8fc621c27fec1a70195340e683872d1a053e5636791469a2334543968d109f0f04444864f7f9c5213527a4c6e90a613d1e07e812e98af146c28e850f18ad3cf628d850f13153cee65b872b19713b863958a669dbf1cac5df415b8526056a623c065188d23b606888ec90fb036c43e4117808e045a6e5c0db1b953a86074807c813708d404d4db9852636e23b1c0810ec5210e07088429c73035c0e0498381b6260a339c4870ce5379e0448de69c5b03d471c4e27808238b23d7c2350f5d108e71384229997121c6654c3d8c0230f2437c0d510dd3a0e0d6858e9cc7193c35048b981aa22e23fcc0df0ff11fde06e87f68fe700dc3f94e5f8aba398a71dc1db1cbd0e8e23b83a293ef06cc4fb4e21807e38ea708c5671c212b7e0d4814894b706d491448e78bfe2f4a42ac56115bd1cf608188e6892b193452d44418e1a1c3c0bb802f0e16470c06491fb036201da030c70f0e16008406291890882018402f849508a203dc33580250e1a031c8fd86b108fe3884031857705221cf4381859109d601dc92b925b10aa0dfa2a6c1b30a9935de1b18d76927306cc49c4e718ca219143278e71017e02ac0548e6b003a113a738c6510c8a193c2c0844b1cd600740564e6f8bd22722735c71b0e3239a60b585551ccf1b2c8a44e65810602141a3427383d609ca731c16b1859350e270885b8d7a45a23d9c6051a8509461288bd310b61eca08bc4cd022d398601680190405397e18282209cbb16c432385d89cb70b1c1ab834c9b930e841fb49c99392372272cc48f24f936b60e98dac9caf01640974e3f877a30e2691ce3f1a464032729c6151ca5187e30a86090c3e347a63ac40b1c3d31be6378c750cb631da637c6610cba31ba72ace1722a11fa670b87e91e0d385e2058e168c43394c63586211581394e311861f15e138f62ff86150c2631ca303cc6b0c0e319a502c03714091536085854c9bcf017c071912c840f03dc0bf80d1040d25de07189769b87013488d4c2d8972155221cc5bb00650e8e1d184550871283e1bf8355229128160678c2d00d528066f382311c79248e02484150b8e0f02103c207124527de245854f0b191da61b1876893eb27d44fb8a0503d2283a4fbc1e503ce28724fac9f5140207ac4fb4daf803a0e9c6d782c51b8539460ea82208a130a4c07086950a11393e02b80a49b8b17a46e24e4d8ac6139a725c18d014d392625684ce9c8f14ec2c44e458a9e05ca721c1fd0bb933c695187bf19e1390601f879f830603443cf4e3f830605f479e4e1f882e387a71ec22b209538ee0c180d1012d2cd62b28b349c7300fc0c081148f1b04543bb878c9c6f45a435e84e29c6b175c36384e69c67018c717c6ed0bf123761488e2e8e7b15ac06380c500c2017c01280210d861ae4386849523fe462428584f70e7a2372717c2971da538b61378098914308e44504e2b8c9a36323c2c57b0f0a1e1a714c8370f720b922bfc7870f0a15fa70dc0d904620a4491181590e9e000c03544239c36439c21190e89c37106470d4e27880a104420790ea9c4b0a5c90f42118456084270ece1d1df9388602f8e210cbd388e8d185bc9c43031c031805f004a47fc03ac0750d61387e21090e89c3b3bd42018f069c37106c8774e1991e21cac47a4e17883e108487747b585ca083c3ec87b504a138562d785d89bb7376c76745fb853a48da1c0c3810e3d17de2fd86bb0bed384e709900b03023d1a709c18302fa3cea708c657014611ca707c3a5087138367068e831cda05fc7404e0d9c1a39c40c08ea09c1b060c0be8e6e9c1707ac2e84e098c9e191422549c9802600144e44e038fae0b72700c64d0bad37fe2d285c89bfb0d7c159839c9bf727f404b4df589421cd42514df18dd60cdc8b94def8caa1c7a6f5c4f11fc125ee1d0897a9bcf40ec11e907c9bcb089c1158ede9bc70af40f485a517a61b8c8d44de1843246c409f4ddf86c2072a6eec8ad215242742f190aa915b22b487885e521e522b62f385e921f5))) (q (ReplayFast.packedGroup 6 0x2443288e6b148e284c50e83bd0b4e0244735881b142210bc0888a1f0e5629b454d8871025618d432c87210e4645bc7ea4a6d8ca21aba50fca1d0122284c1de881b022219443278e6b1422193444a8b1f14f22e1c3a5850d06022a447bf4a1d943e0242509ca1d012128463268651085e287450f8a99142229b45094a998ca210bc0888a990e561cbc3578adb10b21e2c54e8b6a95b70ef43288e3f03d22a6c4388a9d15152a6e3eb883109aa134c28686ab0e120c9c16f4a998222194444a8b1f1532218c3dc83011ab12a6671f8a9183d22a4250fc64f0ca22cea50ec64d0ca2459240dc0911cd646c421780910ca239c4326864f1cd62dfc5c58a1f143a3f3c1de85a705ea024c22e881b10321f3c3c58e3f0c6a079c32c85f7153e1c847ba83a71b9a0faa50ec2f5173e287404981ff153204ac6cf8f131e52091411f822d1cda3c6478a82b71b9d287e326865115b63f3c54d8a21143e29b654e88710f9e29b254dc3bd0126117440d88190f9e1e2c71f81e7153e2a7454d4fcf8c9e2e725c5cb7f0122193c735864d085e22545c58b8f142a0ef4049845d10361f3c71f81e715252dfe048865116192b6e3268bb687bf169c0f5863516fe1ad20b7c5df0bb20f7c56d409182de02442af870f23863cea5e4c2bd05b929966ad82e493d31b248a4416f8122157c0b786d11b3505be048855f02de46ac55587c19dc2299235ac5a718720ec423986990d42023c32c82a30c6a1f0413a416f8122157c0b789e915562f220b7d03b01223f3c37c855f08860234555855f1b361ad42aa816f232a1cbc478918ea32b23ec8c7d1631cc5442664e82e48df30444217872b0e66341c2d38b7103d61a6432c863510e21f5c3e782e50df2172a7e7cedf0abe2aac5de4e69977e199c5dc4d8b88ba362c2e74e43877a024c4104da385c619646d187d8978321c43eb82e28f87079457140918f3202448de80910f8632fa5c0c50d084d1f0e81d8bc1012240ec387842f23722e04397889506aa32bc2d391bb03d631fc0498f3b10ce15245f59149057a1afc72187c310e209d431a82a30cb21a72721c7d705ba32761939172970326c4048c79901222e048da4c978a1a1d2a5c0d03b178240ec3cc8091236210bc5238a4314be169c0f58e3f10b21e2c5b7d1950c692d663908634948f284c3978a0c8f3315841ad8e68812340ec5e0903b01221ca4088842f191a1acc04987990e5e225468081eb077a117440d8bff0fae469a3ccc1111a4a0ef444a8b588d672e043978b6c812340ec5e080908d5f2e1c3978b6e895f078470a4091948e044481d842f1c860244257872f0d5e1c742a38549069e45241b482bb0d7e1b2416686b301263f3c5fd86df0f320b7c3ec87d30f4e1f7c54e82ff19fe2a3e10485f88f330ca457146b38e5e32446448be3235e169c0f586df0fb21f4c3a1878f095630e464183bb22123122357d03b148e12bc048842f1c86044438786af01263f3c1aa88671a091abe387842f0f32169c0f5889506aa366c43386af0d662f9c15e82e30fb21e9c54e8635238232723ccc70f2386325a257c091085e40ec5238e43022212bc38e85470a92452415d82cd151e024c7e78d0718122dcc16f87db0f3236462d0818896e70ca45794a8f994a326464991ad03d61f643ed878f0f5a30e45e883bb190a442462644af812210bc81d8a471c8612bc0498fcf155634aa257caab1949024681d8a4702222cec048871d0a92452415d82cd095e1cbc5b48b170cda0b7c3ec878f1c7e2a260f48a888cdb0ca454444af96ea2dc458f83bd06020b7c3ed87ad1b210c061948a90812340ec523842f1c862cec088870f231e2dcc2d383bd10420204048889506aa366c4338b1d0d6e0af436f834b06d22a3c16f87d90fa61e9c3ef87430c6a0c0425584af08fa19b40ac4a8f86522a3a5b9c70f16e6470e1aa8866a31f40ec5c38aab8d9e366a410c11108ba206c41088310f36134c55584a902a2155259dcb430e5e2cea721c1110e661cac53c8e430126341c7e7c1eb077a463a721cc99112a169c0f591ad0fb21e3c565c5cb0c362b2a53cc72b02222dd45a188950b4e0ef458f8fcf0fb21f6c3c787ad14f1291e81d8a4717832c3c2258ba3891a1a62587c031003a390a54ec5ab0cce18d2523d03b085e3b7c54e871d0a920d3c8a486bf177a2edc5ce85a7077a2c34049845d10321e2c31a8659148d2a7676f903b0e1e10bc1aa886717822e8c58783bd0126117440d87cf1c7e079c54e51c18cb217ca76fc7331dbd46f6528872f149932fe65f872f196546ee5a6872f168d46e65d6872f174d46d653b8a638e5e298a536c9f51c7d290e525872f1485297e536872f14bd46c6510872f143546ae0b58d9b0d6a1552770c7331dc12d665c08c0f01262d643ec4c8d991a1cbc6504c0f970246ac60751afa35a1cbc5f191ab167546b65a18be9235707ac8d3c2bd05c54696648872f19493416695872f1a093226644872f19311ca63948bc6961b2c443978b0c973b2e943978b9c976f2f0c3978bb6a3470d54166837b069946860f58e3e9c870ebc1d38e42a33f0154053481785fe205c6ac519d90c2218c3dc87ad23370b8c35584d2a32b196434c518f9c7e362c22e4f3b9e7645663978733198536462ce84d4979334e43978d1294f3172437b84d494cb29e43978a64977b) (q (ReplayFast.packedGroup 6 0x286434c848d23f600c41d788609433193c34c848d0d0d2086410809f012210bc2c0844f017e1234018801d075a0ebc1d39105059a088450e907d07be081450c8a350e5e32c454e88710f9e287a51accbb19022d345f68c51197a2b4c1dc81eb041e40e250fccaf168e1ecc5674a1997522eac50c8603172528763268698859b1b3c38782cd0dd61b3250ccbad17522e6c5d58b93153a0ee48c44a0d8c9a1604227848d14b22c3a430c8950d420adc10e88610d7e17e2430c35501960df41a54821813e3cea36dc1e515a11ace3c787b287bf194434c43018d7e45ca04fc09f0ca202443278581089e00c400e864d040a0e9c1d7848d017e0c0488283df0db620843598c8d0e5e22541de8b6d1a1208840f5903920ca17a482d4821a0fa283236dd07d10c10f7e048809f0c9e113c1d78581091a0c048828651006200743268205074e02fc738842f10420f7c39786db112a41f43ae81eb14320ef4832872120c128666458c490cce0eec83246db8e5e338c67f8895095a16ac36d8a9d201a2fea1efc3df10b21cbc5db8b0d173a39a41de8e3f217209b47bc48218c9e113c1d78581091a44143288031003a193410283a7017e20844f0889520fa088435a81eb13420ef482d906120ca40e42cc85e91a1d208683e832e86034a5404f86510122193c32688210b2a1cac39788951a0a46943578ceb1802169c1de81eb095a0af436f8300942308742fe4821889e00c400e8205074e165409788951042346c6528b87077a07ac2cc90609043169c3998b7119da324c60181eb095a0ef415e86d9060346a461c412f943a34aa04fc091013e0c04367812f142220845314a118d9e29dc410c81b104128365dd8ba1092e2e5a430cd151942125c63b4301a52a027e18086cf025e024421788611036027c54d8a5f0b4e284434c86590c6a21c443a87d710621ec450c872f141a07ac44a8a2b13fe0af450dc32905b928665338a5d143243fc12d8a569433299c52e8a41095a146c1dd84ce9423286c5108a191b422dba40dc70f1b691ad65b88b37092e2d0a1efd16b0f16206a197cbbf174a125c5cc4301825e024419786d106022c3c2278d9b0ace1f02197c12f01220c043e0835b1042159c387871f1042165421783df0cb21a740ff832f0d5e34140f586f91bf10cbe387871f085e1cac3998d0719da2bac5b881eb065e1ad46f68859070e45ac51a834e87bf284435783df1a09284639587331a0e0f7c5b846f98b321c8468d45959dbe2ef2180c2b301223f4c18085808a5b01741f443019b0a027a097c09114862a6c521812f012214b444a85950e5e1acc5dd81110602339c5ff81eb095a0af457382e30fb21f6c3c787ad0f66134464b8d088b2b10bc67c8d25178e12b40888c0f0fa61f6c8b587ad0a7e13442ca8d148a5b04bc889812f16c90c062178b6116da448c56a8b57166214b48b6412f8122290c54d809114861be450883010e5e04440bd842f143e22543ae81ff148e169c0f58adb095a1a6432c848d0c6a47ec4388875005e00743eb88310f6204bc171910909a214fc7d482bd0dd213b45f84adb97ea1a6415e8da2948f338c57184ad03ca2fec15e8a4705c61d2c3ed850d1a811d763978b5d162e2da425682bd0dbe169c3ae87e30f4e21148a88634943f1cbc08886af1a0a33ac2d381eb095a287c1d883bb18c61a6432c863510e220c45c084d0860302440bd8a430df22844088842f15b622541808b1f0b4e07ac34c8659091a18d48fd8871006200bc00e87d7040a04bc1718fad057a16646014b1f885e341c6778c09224612b415e8cdb22da14345b98d4c860310bc5b38b7116ea2c7c25691230b4e0af45ad916d0a1a0c0426886a31acd2b6e3578d0503d6287c1d883bb18fa1a643508429091a0adc8fd801d22492b2e04981888df328440488a430df22a6e5878ba323f5290e0bd8091013e16042468a58942305ec0488edf10c2027c34c870f085e196424691fb075a0ebc5878bb70b4e18d443888750f622ef4367889512ba1cbc5c68bb10dbe12b429f87e30aea0aec5d786e90d99218604888219746160240dca9d176636245dc47238e461f62048c0910e5326c439789a48e470c7c3d382750c6a0a8c32c869e8c4f13dc79340c781d6373a048c091085e39ac06391b50c9e1c6439486270e46390c64647238c9a3494359c72f1a01189e32886b2818f0244735881b0e46284406381eb077a38fc43088630f5a1ee48cd90fb0e5e3e1a063c0911cd619340638a5e876b352c26a40c79422206c39180911cd639c438c8689085e04440498821076a0edc521872b0e5e29e444a80c70bc204ac7908f271e5212141fa862715331dc440640c78c9a2fec67f8c5f057a1b7c2d58a9d04b621c40638cd0948f2fec5238cfe94f319346824a4381221c6440d8723142210bc0498821076e04443268c6d148634ac12d8d0719b62f4441b879b1b21290e048864d143b1ccc6834a118122193c7358a4310361c8c04886510c9e39ac326842f0222284464485a703d6287453c86e7221207fc3ec812b0f4e2d647d64a798e56469250ec64f0ca2225450e4a47857a2f0454e4a1d8e5e322c8d78bdd15392846088864f0c9a194464c81eb143a329450f83bb189a096c6498c8517a2284441b4a1f8222467461c4a1d8b4e2b2c509c86314231ee444a91ac8e47) (ReplayFast.packedGroup 6 0x23ec47e889518220af428983b107b20f24523914902a2167485545138c9a38ac58786e31a650cae94a91a5086621d479d84ad06b623cc4788d1b0e5a345c326889518020af436f8a1f161e38541ec83c903c2291c8a4815115d22cdc1948e0310890b7e399872b10ea0b34257835b1e764a548bd88f511ee2dc464984ad0c9a2834219889518060af436c832b161e0ec41ec83c905be2cec52385130dee168c2d5834b19b2436c2ec8d0f04a638ba587c5eb0bae05442d19167220d2c362d785da95cf193470a44af8b2a0b3425788218e5e1ccc4104ad58e664692257cb0f059a2b9c43a84af18022b546758d13057a2c3259dc7430fc61f4c40c887105ba11741368638961b32442198c63076e0d6c68d86df0e5a345c3268b0d0a32287c7158e150dda21de02e8b3910ee07f250fcd0d143e2862586c64d0866133c855883302a21e9c50c8e2b1c2a1e4e02e8856895f1cac2578cec85bf0d6c72490ab106620dc0a887930f7227a422e82df05ba023c08781e103461c642ec44af895a1cac94a8c0318ca2c348bd82bd0db20cac28f8e490c9a20bc41b87430f7216ac16e84af1a1d2cb63c9883295cf0b345738875165a4a5437e91a5234610cc0a88ad121560edc4c84b3799222b5467591071a252cc60cf81a301ca02a2596d159196d2b9e16691a302a22c3c39592950e6633b45868c9315ce10cc8554b1f895a441a587c8751e752c3664983b718c929762da85b314b92b9e28f898c8a4332e42908c5095b72b3c0f28b4695ab33ac2568cb695a3275c4c8851b135d2a6e245858e95130224046846e94f340bc2cd90f694c3291c1a545198a32315c28b89ae8a33146453c8a608a33329c65b8519189d29e6289851f18a929b64c9872b1321298e045914894c3318c2888cd694bf0b1c091833905dd262e045834e8a2f145c290898a94bb0d6c523803302ce452252cc98d0a3226d2525c0bf0b11291e16982d5006529060458089034528ee05f82b8932b26ec219899492d315044b44a1f8b56402a509c6d11ac928461ed83a7089521de368870f05a616d436648758aca0d6c368870f059a1c7c326887514220f5450983d510ed28468bd8565142221dc509c7351946125c63d4a118a5e350a43bcd191926126463248758da20d6c38785650e3e193439688618e5e2752410cca5092e31f23eed0d9219a11647b647c183920e6237cc64d10cd1ad635e84d722d119b60f282dc8bd727a42eb43df89521382197c1b9069d0b363688653103508560ec81fc830f0e9c227412f80a60292012c0250123274c39789ec804b02440c388610b02123401287190d3100960c38091004a21842278581075a0f7c1d782cd091a441450e83a70da610bc6cd84e10ca214342978215065e169c273810f0bd61cbc097866d108a21c431a8a9d0e42339487e8cd28cdb0af43eb87a905be07ac33645eb8d6a07ac4ec89930bd6125c64f45eb8b4e125c3018a12842b2edc10a872f0bd51b762b68bf28bd7317c6688cff21e6338a10accef19b634846368c091a0e15b425885ab057a085215dc56f198d061e048855d1cbe009425c8555230e0aec225848d030e44142fb88950b7608720c3c091097215742aa802505760f7c72f91870896123450e86f90da6366c3288151085e1b740c3832f865e1cbc41041878aba12e443a872f0f821f744e88a9d030e2cb42f58b5090eb169c35a887510ee292c24b8a4090ef169c52389a090eb324c5238a668dbb322452f89e10e5e2da40c386dc90432e545dc85eb175d1f765298a610bd628ea3e0cc83191617ac62446f98a5e2d5421592610d3d1b766838a9d19fd1abe0f58a8887bf14ac8a1412f97fa2fc42f58bde804b165436e82bb0b0212341ef86dd0576113c1d6801d00621604246812f004a024421788210df215948c68d05234a1abc44a81eb0dfa44642d387c10e5e304424b82bd18fa1ea4294884521fe33823e0c5a71802286415e87a910e11bf6675872f19f91be636e82bb089e00744108031040a160405f80a9091a04bc68291a50f821abc04981eb1ea21be47aa43b98dde16ec366412f825e165215dc861012104be36e809110c2113c0188581091a0f7c44a83a7075a00745068025057615948c684e70a1a043c3958733025e324c6768b71180607ac15e832b0db20b7451a83b90dfa3194258852919b10aee4308a0d0b0212341ef844f00620ebc01780c906aa05cc8d1914905761afc508872b0e6604bc6878b711806169c30081eb0fb92186369864f0ac6366a3eec32b16c51c8e2ba8cd08dbb16540488e5f0f821c8c04886dd0da615745368d9a8dbb0244391855d0da6366c3288e710c9a193c25c855513e61b742d38151085e07ac8d28093030e2a7431a872f0cb21c846868f5110c208140ea85f68f531f5c3e782e3143e173a36ec55d0da629e46cd418790ee21d43cd87a9030d17ae36e85a70cce2a741f7860310e21f742f547238b2a02443918e5f1dc11c8e048872b0e45291e04981eb1b160ee44c94a139426172a391c55d0da6366c327864d0ca210bc09785a7112a1ccc6498b711806024c0f582bd06561c8c16e4a4380b60f9a51aca651871061e049845d030e287e1d8810f09cd286668d8a9d1a1921862ae84b9013f017402c84e68123027c0488cbe9043193458740919042193c0488025011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea628388b50a051e661378a048ecf12348c9475d8c0634c2309c6190c36184c562474d83d22a0a390cc7d0e5a31e2336c339072d18d68d488e68a7f159427142dd92360b7221cd163073910ce2dc8438804b0094395843287730ee401943df87620f7a219c43313b112b602e83e700620802219c733004b00944eb8025065f1cbc4f942d3851e33c20b3c153139d00960128167139e00940b381538e5e2782012c1531aa20cbc4e981530cda161c1ad889510aa159419781670e1e169c289882f004a270c4a882d309521aac2588b5119b2320c0f584330f5221c431a872111e10b4e1698be3162e300c5f8843303d615d447842d38b4e0af416987670f6226d44cb89d90866462a169c6df0dca33620a9c32f13a6059c1698877108e054c19788950a26096c1f189c312a226944cb843313d207ac3ae8b7085a70cbc4e98895065e211c169815310ae1e642568be3162e2e345f88beb08660ef40f5857509621d3461c44ad912a0cbc42382d302a61e6442b86df0b4e254415e89a5095a1d0c3f18859108a14fc5a891a1190514fe25685750a7e10cc4cb47998b4e2d746628cad17ea2ec447e86e509561e6242bccd91a2a33b45df8cb90962169c66c8b711806324c37281eb057a46a471f42d3908e0cbc1ad82c706722cdc0b587090a1a274c4e189a505a6265a423c70f06b6159c3278513065f0cbc6a8832f10aa1594397889506b61c3c336915f105e25744e6884713da1cbc42b8be9092e2f8242bc5a70e5e0af442b84971341215e3978c4d10ae3162423d17d0a5e1af438484e109c60c9c1d8810f0f8228d44f647c183d6211a336c85502a612e4336432f86b61c3c197915f105e096c3978b1e8a831f04065432f912a0d6c387854122be20bc197872f13da25d439789cd0b4e257415e89a11382215e21988568a83059c1ad870f058e0ce459b82ed05de05440b5810f0316047c1ce8541105e0adc49a907d11ed150639a872f0a8233ea4f4c4ad077a10cc61c885922d614fc2b58025077a10cc0ff905c9237356c61c48f183fe41b242bc6e50962215a3a6c74d10b121561ad8a5e82a722541ad870f02d615841978855097e160c2c2815322920b540a388f091fb2ec48d08c86865f0d6c0b58e67065d23c6374844b0a0e007429588f090ef1ba443ac33922e5215e8b390fe908f2a44588454193821504422883117a226c2417c5670c9d0cd6375833522e51e6615e91a88dfb15bc2b98ccc8df315bc2b989b28c9f193c433432f8ac205ac1ad8ae10ab20cbc54d466d82d60d6c5048ae108860cbc2c745ed83ce246a2f5c0e90349167610785ec8b2b00c426342df83d62f22169c433077a42ac0a89148859b1a841e8842883270ef472491390ba1059e1ad870f10ea0b342ce819305be4a541638b0f14c623f48a4815102ce460470c82d30b2a3cec2f5872b1922211c63145eb9926211c632459599da1cac37e41938b3a0b3443a88950bd616540b581930cda32d46598c7f17d632b465c8ba710ee10cc15e8cb1153a2b3c56d88710652380a336c1930b2a05ac2f588950b3a0b3443a851310ee25444e184ad13a6265c4ec896b127624944c689d108661b7c15e8329076e16ac59d41938b2a167443a81928b2b0d6c2ce8b370b2a144a2f5c8950b3a0b3443a85eb02a205ac0c98513134a270c4e98997086619b4193870922e6143435d90ab07623802336c4ad220e21143eb895112d624ec33689248a272754257c72d13b1064e0b58151059a0d6c38782c706720bbc3849173021e064c28686e70df2344465a8b43095a1344419882f0f4e45ac257872d0a2517ae1ad89e9166e1e6438c85eb0bb20f6442b479986b62cdc8a4830106b6452416a879907120d3a5a1cced0e5a33a259bc2c72291208615e84ad1a991e660cf81a100a604b22cec821059a1e6416f872f10ea167458fc9a1092e264a2cec8950e5e0b341ad825b22be16540a88b1f166e21142ce89ec966f1cbc3eb895d12ea0af459b8329125d2cde16e894703ca24ba58fc72f139923ee39789f091b7175c02e81fc90431cbc43a8821196a3cec46d82d311ed208639a87330e5e0b3458f8d3b11f60b4c4104b1f961e0b1c39a872f059a21d41ad870f067223dc177825b2292043c0c986f91946337c67d8d370866448a50fca1f13111446288898c961f0d6c163816b229123ce05f858e8f3321d43cc82df06b605ac4f485610da21c3c58786e9097e160c366855905aa23ca587c5610e1e0d6c433816b065e163c05f848b069e363c2ac838914bb1af48b944c18982444250dc48f0b112866083814a85a70d6c1638a6311fa297432682d31c0217640b392b8908f10cc1db8b1f2156211c28f85190f4e286c50c4ae984ba201a50dc5af0da21bb471986cd0982286a288c5111369287e28a89a294370f9488885da91fb047c0fd82f091ef0ce447ad1731e921c22479c44b003a23c60968b308cdb0af433648778c9a1b9c71588771c291e4e15e81e514351b6659880570345168e6c185d68b3b15046428b1f195516564f4864d0bd61e4c2ec451399d2323c6858433153912be6498b1f19d90b7e16f91830ac20d6c3878a128657122c22542df8b2a0b7c37e872b0e6633b216fc2cd095e0b7c19542d38c9a45242f582d305aa360a195c87506b63cec94a91a5095a10cc195872f22ea) (ReplayFast.packedGroup 6 0x6ac0e54d178e6624925b4c17b1a211f0e2a7912a8d5f1abc3e18b689a2b09e40ff454197161502689c8c1178d1ff68ec87fc9a2303545e384571bf533ae06d8b96865f0cbc4eb451d8a3a27525e2cceb0d3122d60238bc48df31be445a89d88b3b1b8c2ce4d0da11e3fe417e90c69a13069c982424fa32e093a46bc6d306ce235a682c1e906520af46bd4d01875a152c8fd4869803621a267ec2c905d933e632a85d899e303a40e54ced8ac60f6c2704ceb891e310a673cce11bb63af2670cce1046208ac8274ce1a08208f484048478e2a1c44142884698a30364125869518a1070e2cd81c299b30364147843099af1c6438d81a099a31b4c386855d0e3d2dc63d081c096531c6438e82889613012c5b84a7f96522c240f48a7e999b2a741d38076997f016c2704b59891e1a0a2dbc5b716b12c6665f8b190302401a663c6530bbd331607e81010aa9330e2b284e6997f060c58c4cbd830605f47994cbba186179c84148038742179c14e88029973121c7374cb7819e01ba3d7c22f0f5d32ce2b184e8996332c40c0817d1e8932c679c81832011329e6538f20971f2e3c78a4caf9e4a3e340bf8f9a995b3e240bf8f96994f3e640bf8f8a971f3e0c0bf8f9296333d0c0be8f36960f2c1c5c781e516312c1e0f481e7160d329630e8d2691d703440c188eb1c41328e125807285d70bac3f84ca18446087c18681dc993300ac1f34c978916153c3ff4c938a76324624587fe991f14ec0b9445188821142646c3390e11322614e9222990f0e9423f83f4990b00dc0364c638032318a641c1b302e131fe0db814c840b017401983cf040931f604280831e6931de4a380931341318e01783e698af00c401782d710591fb6042828f0fd9314614782ae989f3f9417b8fe0989b3cb417b8f2e8efb1df43b24a71947a1854538494f92a2253c2b9895c90db037c4364b4382062d0a624c04d025907b62f381ed07e930e651283f5185b0034009866e98470914743488f880e223a1d7c3af0ab215542ed8c11874e0caa5e0c6471781303e07d814a980306d40a64bff822235625fdc4770945081602e8204918b0c04176871b11892fd61ab82f0875f1b1c2aa8559075e0caa426c48b089111b636a846c8af715ec0ae91c710992fce385864910cd2dde2db85f4918b2ddc8b9433386ba0ccc4624bef80ba2cda5f6c5e90bca43523b7c0e10edd2fa60ee822096d700e407a817d01ae05745b5806c924711544914be185f608d46bc4bdd89de2c7a5eac4851b8d2f4623c84f11b8d2f1e23f83a507e5165e2cb8e38870b0e1438f4bc58742100426683be978316c431f4bbf8aba30b25decbb924c52eee6ac8bb99a922f423dbc487039e1eda41ac0d710692ede2b2915c97670f547004bb185f20bdc7f74baf8372366c1bf4bad88f2372a421c29510852d663228b589643194c5904bab8372379a5d3c0d31c4d05a62b0816883e319540f84b3b86ae2cea5d0c55d17892e7e07d8ade973b0eb46d741ed848607b25cdc36117dd2e66149929323ea36e23dbc5e90f6e37125cbc417007a01b25cac06b000a084a463cdcb081644ec09c80110006231a5c9c04f22ed2e2e15880ca970f013403c4b818222498a5bfc6870d3111c6044808d08e1108e2118e1c96e71af435f810c96e3038c0544b6f8b660f3c2eb415b81a6056a42bc56110ad18c631885de96db0e2c03b4b6ba38e1d424afc5f10d99215e42b855912be06cc0654b67889e01da5b2c1a723092d8e0d281a101fa30c25b0c05b02592d760d5819c96b724bc397892490e307ec438446d858a308a138c25904e105d632f817508d92d6633d863e8e4f1c9c8284b37811a2cda5a8c70d16a12d5e5ab90b11ec609b48264b5796ae09a41378f5e96af3d3c135904696a30b3c5a848478cbe01dc71184a482d305a44234b51897e36625a3c05100f52d0e0d78148847719342ec417582ea08ea437c04310dd236e45380ca83af1b240eb88da96770b1c1774acf959e27ce4ec873313e52b3e395872f13ad282e0168a0a80c301840d081a501162b3c07e8a8d00b601dc59bc3a700652c7e0798138961f0acc1464ae181ce33cc2ef4adb8e561ccc4ec4ad18da21c7c36085d88c630f942d985d88a37146c3958ad084c318c41304acf806200b43869185236e032454ed1ff00ed0c861d68448863b0c8418e81b5029113063688a910da228142604a4b817a292a438c36510e12a6e54d855882c7058c0cf81a902192a461628d98923b0d0448e480990120c6a541c32b0ab105960b2855490e3444448d887094b31bbc16786cc90e3046417747af90e23ad43d790348a2f145c52c424f83ca093a531c1e52331297e1908a35820e1b3250fc40908423b9a502c6f11ca9246e16482cb00650b3e1678a048d3b36f434e4871923621c2502c2d1006527b6343869e93d342f47788231212927862678e490956331248dc23d044e3b0a47ec12305e5148677590bb0462423a28fc565220200cc08d84e28a37146c28f852091ef028c6af451b98fa330c28d8d1a8a3f147c28e8c648df31be44e18575136923c679e8a1e916b273444ac56d138121c683c87af1db108be117824d049208dc76048598c961c2c38f47e38fc641e411c8ed890af15842a94855857e0af45ea419183a60642423c4c50aa91f8e119824b1d851ec64c7872d1325)) (q (ReplayFast.packedGroup 6 0x248a502cd631ac200b40848e710d9a281437682209ce300b42f7821e9cdf104479446fb9e4a3c6c38286fb125938c623d8e309cd706e42c74e698136399e1c38f1a9cbf021c218876d1cab167c0e24e438bca3ca271fc0f91e3138e602f80eb019538ce14992229183104412683f5118201ca717c085053248d2612c82d1849227e0318d631ac2227c0358f13006a075401e8033105a3c7a713c3f50bc2179c3138f149c4703841ff882717f61a547944dd5a5823c9255ec1b702911f1e1ff8f1f00a21f1a54cc5e71e51248e0a78f0c8c4f0aac10f45c780324502024c3a11baa11e44588a9903da3c64070869500920fcc2e3848d1e462fec55e89228b8f03a402f833101963c340d686268093171c02483a1100e1dac4918f23101e1d6440687711baa01c47368a9903da123478c86950c52179c78a8063101e1d6491688b108f203844c087d11cda03a406581ab246a0a4c78e41ed9c3e3c943a28f1f074203a46ea847907a23c4c6c4804907263c6c12181ed1e2a449400d821f161a249a54cce1f1e4a1d1478f83a11e5614243458f1907a23c4c54c824307263c6a70fc0e90a1a387c213807c9c3f01448934e1d81c21a542534dd58816101c1ff8e6d1b8b3c943a28f1e9533178c78f8d890806306454c862891a302146ea484384663ca23e3c3fd00f51e262f28dc50002002c46846739e52142614a869101c211e420487c71086092c1248233047e39b478d8f151e260fc41298f111e3a387460c839f001a0e94105850910be3c8c3c4859b08a619cc793862f06553876070829508f248b491a87d1810a3c5a3e3c5e308120a5434880e108f21f2c3e387d1245a1f143c08c1907f219cc33b876f094e0e7c1d285730c5e114c791832b1e4d38660da814d09fa3c942068f289c273ca411683d11e25380e2f483a1090e0fea6fdc3ff08163bd26fcc59f0b26407a6aec05902512c6658c8d5c837f035c0df4ded817a4492650cca11361379e49b88ff022224c20b2c56102c9376e1a082649bb313c409e4dcf88f2167c20384a69b9b01741f547eb819e1faa5fdc45517f5371614f82392611359e06d841f094e1f9c0364d47a53e128a69ec48923e12dde373867b16ed34de00883f299cf339c82a908f04563baa673cce7047208b475a4ce7a06a09147614bb18b6e088a3f1c7e32082093475747e38482090c7674521864e2ec46b6422f845e1f8c2904ca1a1f625725b8c1d703fd2d7e11682391d7d264e80c82391d4d2266122822d1d5122163648a0e8f1b2d7c3c68e9504623ef2440c10902e11e366e282331d0d1636673858d1b32359a2c6cce7047e09141168ec08927229c8b1420796560d840954045808a057e4c9872f1319011632286a10b1a11bc022815f0812081a0afc0450812057c022840b1d3d057e32286a10d3201140af867d036e13f42c74207914e191434c86a1008a057c2c682070816124c77882b7112d124e32286990cf60114205858d0d42057c3c682fd05f23b3c2498eea8f1b229c32286990cfa1a84022815f0b1a081c621840b1d5a037c23c916303663a9404180f723fa0a6476b458d808a1634108c40908160ffc77c415f8fd203ac03c805108120ffc20390ea808b011445386450d3219f4350858d0fd23c0470f820702be458a103c017005634dc6a383e882bf01142c68f0101b6387c3f486450d3219ec35086cf017a06dc0dc81ad036640048729017040e124c84f829d05fa057c108805d20d1124e38586cf110a135c650415f81b6439481680f701060a7417e878d02be47f47bd9205092605fc5b8478d817a19143858a87117611a4054420781ee40b487290d505f2081c7bd91e100ae05ec54380a48b1b191407c86a0808b191435080f9008911be075807e81f303ac03e4045914e191434c867d0d4222c4621867b0fd2108475584151de6011406f858d0b0e39640db81b309d614ac7778e9d1d46221407b8ec91b9a0bf423b8db11df61dfc6dd91c71daa39f40bf8898808b191435086990cfa19ec4538c431d5614ec07c8ec9199e221475b84c90a5613742c78e8f036e06cc0228e9d1d4603dc0be878d02b903e632286a10d3219f433d88a718863aac6e780f90a9e06cc897858f01ce14ac237888107c503e63178ea31a7a11146d38ed503a6376429584dd0b1e3a3c0dc80f502fa03e47774dd996f60f8a69ec5591a7a1ad42984dcf81be13646e588851df63b2423b8dcd0abe224c1f14dcd8b1a161c72c81b7036613ac7778e9d0d1e3a8a6e5c45f0a8a3242442c70b199e397444282211b8f006c01883e8910b1b3c3759173043e38ec00d88849aa716ac6a94d2382460d942b28a4088e3194c2384caf9a4632ba238c56307b611c26e2c23904963ec26dcc26d04d63e826dac657221d36be35f86c90be5368e2088e1e9aaf355c7c04da19e7e400c0c08f909a8f030c0608d470a5616226ccc23904960914819432594c60c941384d918bce3c0a6c7c1811e81362e2f38ee6994f384c6534d4b9a96362c73982691cf1362e135826d1d65362678985c71e3d359e6ec8eae9acb05fc0e04d5f818603042c7437381aa0dca6a6d22d07e9352e73b8eb104de3b4a0b7c65302dd350e32985d69a831944433454186ce150269bc08d112534ae07380a69a2b1b4436a8d149a4b0f441ce49499292259408889009a37) (q (ReplayFast.packedGroup 6 0x2f1a314c02d043602d411083150c523c7240ec40b0f8e39b205ac0b11e42123479183a5091e3c9c10d80b501e200bc00c8021004e358c6b085e11e5210241fa8807238e207419e8a471b6624840858f0e903b02c42f0848d1e46123c7938f21043603c40048f1705323c741bf8a5b05ea1fd63fa8f0c8163086c05a80b1005e00640108027005a00246b18d6101963c5c14782991e323c7471c8e6d043e17842f78e8f1e523c84789825316663c6c17a8a59062a1a4c126810b1e1a001c40e8f0e924317bc4af491d90a636ca420c3871e311fbe00481488f130bec17e8e788c530a6478b414180161e240a092771e4211e43144141801605040364789800e000c01d81371e261e1c667880f0bc21fbc79040499e4201242f18f2880933c841d0847907fa0fd4916882700921fe2347c08d0916002471c84288c4f3874794440d81ae01b2130c29b04c10d4e0428269244907b600482951c723c620a0c4211e51008e3b681c48017036c06f802280133c840048f1500163c340da8f1d053a06a478880df028239b4205847903da27240eec2391e5105060ee814085570ffc44641dd88f2002c78681af1e1e020c0048f1503523c4406f81b51e3a0a7491a922d036e3c9c06483fd1c621a241558f2509da0fe466585e10d0a3caa005c47900123c540ee8f1101be002c27b8f27037206cc78e8f0f18520a7417e8d3c85570ff42128f2910823c7a005c1dd1e22037c23c80bd118e39b40058f1d03623c3c04181ed055648d491683f907fa01f2155c00904373c5414b8f1683db002454c8f1480170774788847901be002478a829d1532002a0eec47900123c540f681a7035a06ac7368f0f1e4e3c7406d84f70d1d05163d081c4828302f403e413d84720a7c3c440c581ba0364011cf11001e39b2004c145017a00247369125003604f2004c023001206a478880d7036e3c9c0da8f1d028a01ac93b8f1708f638ba011c009018a03046b18d61007600f47898f1f03aa087c10e86ef062605046124009828a04f405e801b224a008c0048f0c83b7036c23d88de8047051409e8f1103563c740d38f0f028a076c1a98f16801339b40a280d700123cac09e81d51e2600ec035874f239a34040d88023185204e2004ce6d01ae051423e82ab001200040018a4523f900260a282ab01ae0774035800919ed07760a280d7055620748f78f0f054206c478e4145843607740a2421b817a087400d81d5224a387c73641dd83ba02f410d8f2904863c6411f88051e25077605e8626828b3ca47368245049a092c7898f1b1e322ccc18583071e1a07741c98f10827b087c7948f21043a0bd42f080bd028a10347368411123a3c9c24289211e1a13dc40c913d027924860d48f1101ae01cc3aa876d154524760db81b9035a3c340ee8f10881b3ca48928dbf009e2c346c48926828b3c8410f8f291e4a103410e82f50bc202f448e81451e4e06dc0d68f0d1e2207742788dd9224a1e1c028880f1b923c7a0a2cf21043a12142768ddb12420514786491d9e4a06d40dc8f0d0a0a3c9c277892086a70d4c48e4e1f9e2609147944ddb89de087c10e85e105ea3c84794813d081a1e1c407881989ee0fe2155c2f5017a08740ea8f171e26021414d8ddb10320aac7364ddb85ea087400d80bd224a340269ec08323f9340679481dd9cda035c0ee82451e262ccc66782f50bc23c842088dc51e4e06cc78792a90f0e44ec407875500da001c3f741dd9a7a3cac73680d71e3a03246b18d611c3e0bd45998f130076088c10e806b0bc217c40e68f170e9e49dc0ee8f21053238bc3a089eb090a3c8c7938d01036618bc6ed8f0e9c3f39b406b8f21082237140398f270e9e06cc8e692a91e1d34f673680d71a7a3c3c0d98f271b8a3c826f0c7d123e1371606b84f7090a231a69eca451cda020c79085e3090e10449188d3d048a07547894d3d81ee020c25a4a4585363c5a4c1c2f50439230606d88de903306ac0dc8f111a7a3c9a011c4eb0052008c79084f71e4e123c44b8ea31d0603ba3c5cf170052008c14d8f2b0ee2225c79384f71e411dc61478ea31e31053e0da814e8d270c1c4608f1a8cef122c793424381d6087c8928f29009e01445868243060e3c7478f8f29082a003c78880df01d63c8423c83a11c4e48b4314ce2f1e2d090e028804f1b123c4c78d8243124d0f1623c803b084201c43ac87810eae1dc43a787c523b2036c1e28f2b0d16178c60c84a7094618a44c1921d07423c8c22e848b10323c9c3c585730ce219dc14d8a44878b11e401d842100e21d643c080db091e3c9c34983c49547036c55140498d163ca2007c0491e52371478d8243001d371679483f11e2608fc1c98f1883db3c540f68f191e5208cc024cf2907e23c4c0248f2083db3ca40f68f208093012470f8dc4801f0fc4789400b85fa002c91a926b2512003c10c400b8012002c6f04ea99e1a3a9e18a8f1c9d1f02147908f29019a02fc05e80b91d1e39b471c8ea59e3211e434a828f04d208fc9124e8f9e423ca4066803b08220914037874f1cfa033405f80bd007617840428d631ac23c844c184eb24460a6414d8f1d1e5617bc2f88a351e1a13dc7474a35862a053c0828a349d4739f479080eb1cda033405f80bd118e13dc2758e8f8b1e3c9a73ec4791e4139e678d8e77870e3c72738c28f04d24bda491c4eb09ee) (ReplayFast.packedGroup 6 0x1a2c005800f1e22090c024922d1e4e209c245835397f63c8a19fcf290a1238fa18cc48d1c710c2601087ee850f003c78880210b36167c6ea8f2684cb013c03d424388f20ffc143421b801e3c4423c848f1e4e1f1c2cd862684333c8478a8291001611d440e8a9918710566795848d1e46123c793881d074a021c0e6800b08ea0084004820903aa3c4c78b828f04d20d4c949923505a61a543df922d183a0fcc1fa8633124613d427984f706123c3419f8ea6827f002408591ce82770da41cd410b8446333c789803b019a042c78d824100d649dc73e8f171c5e3a8c754410b85ea0c2c1838f0d02823c72083cf19199e3c4c0668e711e2d02de6678f1280df00ec066840d00de3c4411e80ed1e3102c62d885dc804f0874790821f07421784794800b08f21a4a010cf2100423c3c013848508fe3c9c4fb8f22804f1f440058027020e02dc78640278016041c786810b1e2a009c17d8f1b02763c747908a990162210c42040b182163c5405888d11e2d009e79084eb02163c5409f80271e4d04ee79081071e1a13ac0858f15027e3c9c17e802782763cac3e8848f153202c40858f15004e230c6d2413b82163c5479080b10bd2056491a8da5245a4a2442182191e32004c0e783f51e26102c1e88e6c821704fc79380211e1e042c004813b1e56123c502858e8277099479081071e1a03c401682431cda102c10d85e107f2202c89d821d05ea04ea121cf21005a087479482430a123c62132c1071e1a13ac00580b101e200b40ac84b4842f122c3e14159827e3c9c0108f0f0012021c791848b0a9e162209fc7d10016041c7868f2109ee02de05880f102b1026e54c8a25185a0fea010cf21020e3c340588083027e3c5404d8f19086203142f080211e4e13dc242820b101e20641fd83fd00260e843378f1f04622d1c73640219e4211e405b8f1d004e026c78c80210012031410b80cb020e020c0a880b101e200bc00c91cb238e0c6417a837f067a291c0b0810d0a76099218cc083027e3c5404d8f19018a10c42f080b11086369205bc09b1e3204fc78a81071e1a0bf405b409b827e3c540838f0d01063c8405880f1004e002400582171c7239b404d84791e360c648fe4217842e3cac0838f0d01063c840588475091a123c1058f231e4e203c1d284f7103a0fca218c1071e1a04fc78a843105fa3c7417a8151005e0064010802700120dfc5238a0e88633c8423c8f19016e3c7406282171e56041c78680831e4202c40788021004e49ac27b8f27112e220c16d8dbc816f031473e80b71e2d085e0058f21042e19cc78c4217820e3c3409f8f150f12085a18cc2fd1ced085e7908487042d04fe09f821a84cb130c5254217820e3c3404180b101e247f205bc083016202da09fcf2108f2041c0a88217001617bc78680831e4202c4078802f00320084013802d0012358c6b08431227604fc40a8db11e4e13ac2478591098a296410e421796e636bc2f986c70219064610e8f14827f00b44c141079e420c6479182171e56257c01380210012099406580cd03223c7409f8f1502063c3c0418107016203c401785e9090e10c49498a5b1b4a289433791eb0ef23c9c52282f5002618bc1fd86790aea214c0b043199e42085c795813f1e2a17a448e421792be009c010800904ca032c06681911e3a04fc78a81031e1e020c08381050162358c6b082171cfa1b344428f1705ea4a3210bc2650d061a143448d611ac600240818105020e064478e82170c523c8c4af80270042032c0668f0f016203c418c837f067a458c78c82af0f92471c6d98f270a0239aa341cd611ac600240818105020e064478e82170c523c8c2f0891d1e4118a631e86290d99085e4af80270042002413280cb019a064478e813f1e2a041c08180b1005e358434386830bc21a247908f29123a3c8c52291fb089638242a28453175e0bd423c8409094620fc10b491d92be009c010800904ca032c06681911e3a04fc78a81031e1e02c4078847f123a3c9c52dc0831b4a30e417a8e18923b020c6d2843105ea47ac48e495f804e099409f8f1511872a8c79446298632283a132c1911e3a04fc78a862904c91eae396857c8c53210c78c8e131cda08d473342659e4204fc78a800b1e2e11d40c88f1d02063c3c04180b101e200241328f2b091e12347938f2308624a4c8f58a851b66230c6bc426588ea02c42f488d083a708e4039419182063c3c078862912be47ac0c8848f091a296c793419192be47ac00581031e1e04fc78a8027032217847908f2915463c5c05880f1005e074c1a088d11c4a058423f87ab0a763c8c90d91fb0c5e0992551c009046608e478c8e391cd90646314800b02063c3c09f8f151cfa06443434a5b9e4636cc1a08f16948b47ec225855f0aa9064631781911e2d257e00581031e1e020c0588e7d086118a60058f2b02063c3c09f8f15010602c43149235245a257c2758f211c06332c78f83fd168e39bc736495f82063c3c04180b1027e3c543149293150a390c09f8f1500123c5c6d682f5029918a62438f20827f040c7878083020e04140588d631ac204fc17a83151e3a3c8410d89211e56121c78b800b016f4a4c05b92f2843700b410f413f805a0872058c0b1148a3caa05ac95f027d02c610d80f1005a02c4247848d1e423c9c79180b504420bd440e86291e1a13dc40a895fa27a)))) (q (q (ReplayFast.packedGroup 6 0x90478981d500de009c78f4063858e2fd2001c0491e2a1f440048f0d001603340068e6d23de000c01d91fd1e260bd459940498092004c00580cd00c63c64035874f0eaa1d5c05a876d23ea3c440aa82ae80d7012400580cd001a39b40358001013502d68ef80091e1a003473683891e362f8478b409b80c63c6402480091e1a002c066800d1cda488c91a91ef1c361d3c944800500e6084c1f78f2080c7004c0048f0d001603340068e691cd9012600580bf0172230a009c0091e1a002c066800d1cda3c7402480131e2901260068e6d0016018c78c80ed1e2201245998f131bc201c60068e6d1666387a031c049001a39b4038823d0462018c78981d51e2901c600580cd001a39b40048f0d1e3a01c42fd8f1480e301240068e6d00e200ec5998f1280e30034736800b019a1f448f74063801a39b4118819080933c7402480631e2901be0ea8c2480c7003473680091e1a0bd40a0404980123c3478e800b019a0034736801383ba17ea004c01300123c52009cf210026476418484eb001a39b4205847915320fe2004c01323b2002c004830909d60034736810b0bc23c8473e8c328027002c00480ed1e220c240098f2509fa3c9c2cd879d019a0712009c30900160034736800900263c5408586ed0e9e033405d80b90042358c6b0841f00de2e5c7898f1f166607541898c2480271d3c0068e6d03ba002c066800d1cda3c84205807280133c8478c80091e2a0a440068e6d04620c2427580630e9e47648ef80491532084c00983f68093018c3a780091e2a0c24275800d1cda103c7928a9909fa01247934063801a39b478c80091e2a08c418484eb001603340318f2709fa3c94207807280c70a440068e6d0462121400580cd0135002678c83090016033405c800d1cda008400481470de20c2c1898f1b048e018c3a7889e80c73c840068e6d1e320024010814706163c6c123800b1e52041c0048021028e0c2c18486f109d6178402486fb25823c9a024c48523b200346198e6c80173c8400580491e2a0a440068e6d04620314205847915322722024c063001603140068e6d00123ca4458824b0d2a1084065847500923c842848f2b02b2123c24682211e4e3c8c17a808700e23c3418583151e362e6478e407189ee02d45e38003101e1d6400740499e523c842f0800d1cda002c2848f2b091a3c8c90e880d23ea314478b400b9e32002c794400f881601c2005c00d1cda22c400585e1016e04fc00585e71e41002e0068e6d0016018c4508f14801722c40068e6d004200246b18d61001e08e4122824d1e2a3c4c78d91cf166607541868475060a002c6128f1f12f63c82007c00f1e5622c400480491e2a074c06540498092003c4588009239e3c846d7800d1cda104445880211ac635840f68f13166607543778c251e3e090c01e880f0eb201c2024c8b1001a39b4024813f9e2a04fc6678f131e4207b600683c51cd901260078f2b001a39b414f800b1e42121c02441d3853e0034736847500163c84024c4111391003e458800d1cda0024065800b084212347908f23243a203c3ac8049016e27ac01d8f13199e003c78a40b7801a39b411c8245016e3c52024c8b1001a39b42468f231e4248744078759091e3c9c210800b001e3c542f8806d001a39b40108d631ac2000c01e803b1e3e3c4c59981d5184a0bd418987f4801f00340e98e6c801b07b42f0800d001e0cfc78c400f801a07b42f08f2100923cac79488b100be002423c84090196123410d8f23104e0e946a6400d83da178479080491e563ca4458805f0042358c6b080eb1e3211e420482191e2a17c4006823f04923c4c78d804f166607541828033124230941cf83ad1e3e0fd4791922d1c4500360f680491e56086478a85f10bde3ca40758f190d2a3c8420484790bc2003c78880091ac635840068f0d050e3874413882b245a47d41fc87f709d628d478e400d9e5203ac78c86951e42102423c80cd03da17840078f1100be00841a98e1d104e20ac411922d23ea0fd412183f90fee00341d28f1f1e3a488c79180510f162cda1a9c1ed01d63c6406685e11e423ca41a9828f1e2d0d4e204847906a64764911800d07e90d4e34a840910d61ccc31642199e423ca4204847901d63c6406680bf03da17844588aa3052230e20f6cf211e5222c40f68f150bce086405f80cd01d62a8c78c829108f2102461c42199e423ca40f68f150bce012479588b1001e3c4402f800906a6086478c831901963c8c23c8409091e0e9479383f5222a1fe210ccf151e5222c402f80090466086406543539e423ca40f68f150bce0cfc34a8f18867f3c840248f2b1e5222c40078f1100be002418c80cb1e46002c23c8409091e0e9479383f50b3648b441384a1186e082e028912483db087c6678f1700363c4c89280851e423ca406680eb1d49012679480490bc63c82024cf211e52142478c80f903da3c947908f290a123c64204868b0016003c78884251e3e090c024922d1e4e209c347835283db0cfc4778f211e521024345800b090e22c40078f111b9e209c3c0922d07ea0fe41d284ed1e463c9c24581ed04150cfe7908f290a123c6407584090d16002c24386591162003c78880090bee473c19f84311e3e10947928dcf104e48b41fa83f9074a13b433b8f2288633c8432c85f7067e3ca445880090a123c6407591cf0812) (q (ReplayFast.packedGroup 6 0x313c7f343bf87420efa3dbc3a10f6d256615e82e091df23bc1784955a0de3c1411590a4929744ec5d64929848e0092106c2c3041a0dac17f4275812609d2491c6051bc524862ae8b4e923b08ac7f548f981ee23c247bc47907e523c629d815c91df1b2c27348e78152067246bc65511ad23461b380a30cae0a32464c12306ca330c463c6cb05dd230e17c82f71fe11f8e3f19094917f08f476548b389721d4a450c8a11166347c30e8c72916718443028c6a91432b1c578860315f1055e2ba856f02ae294a44fc6c90d7e1b1436587610bf1084663a82111e01227616182bf1719226632983db0ac638d2448c88903c238a2442c3d31a8521ae8b486bb0bb5215e2b284e890a71aec35e852f15b9189611085b58b6a07542ec46218c42355a045c08b1ff918866d0818302fa3cc2309c8530c261884634862515dd214e4298c79194a2c02429ce530c42185c56348518b3e40c2421c0930005152e87583ff21dd0c862a5848b0641026623b845709424a7c04c484189e213bc85f483f8cb62bfa415c2ab13fa238240ec08324450d260d883491101206e5ef8bfd07de2fc22e6c5a503d21732391c7231a0d20662b7856d18b120563698850901b0d541a547f585f635d23f7c59314f11f8e17d8ffe85b30b6454f81e703d22c423e8c05107d5017e0d580e900be072a321c913022225622abcdb90005017e0a8805f01d215842ab8d3f1889155e06184470aae156444b86c70c851f260da87c783520e5a3e1c085051e48d22e1c517132116fe2e185be8f8312343ff45cd8c0a17323dfcced0d8e2c823c5c0171931168e0f885a28f132e245118111179d187e30f894a8f0b26bc48a811112b5187e481811112f10a6614e829920ed130e26a8d490985053e082814e86f70dec30f477d81be373a3bccd9919c11dc60428cd88edf0364651475d88fa1dba030c70f00c11a4e11886928e6711fc707433f8e160cfa155c47905550c66046831882eb46fc0ba4731819e321238bc037196d1c162768bd48d07194434146fb8aba2ad2189c19506251bd6323889c8ddf020463e46ed8e161ae436085f90d011ab63788b9c8d2f017c5c942d185a2297a030c71500c10b6616c87c08d270a8c623468f8daa2a42341c35f161d186630c8aec8cf3314c62e857318b519de3c28b1e8ce70d541a7466f965207fa336c0e5140d19260728e4a82ab153c0aa463380b245da068c0d11ac918b6093812b00b62e82035c27900d518a602b83a708c60f9a181c3830e3d031606284071bf503160628413083e3bca062c0c521cd086e2d283030bfe44e410d46278ca2235a30fc0250cae206a306c2b707d9181e373862b1666385209fc1ad027d17ee1b38d408be319448a34359877a0d646a28832820f0d7c08345ef93f2182c51e45dd808a2dfa2e5c5cb1ab6130a2e1c5c31a62199c69a45c38cba198469745bf9a6634ec32d8d388197215c22380cb02cb16140b2459187a638022c7cbc50d4114464788511134915362b184e089eb282c72b44c3857e0b8a260ca6511cd12d619c83011ae510e61ae833905da1afc382419383d2064a219c2c509810dee324881a8163191c058430f88f2128a183c043077e1df404b43038a1e0d62013d163004d08a6183822882d740d482882fd1fc903be24784c3037220441b081a5114e12d40b583030116458c36986d501fa3124077430382d61c5c2618811091e27dc448416b8372130c408830302d60dfa181c8a7096a06e4261881106c2069407e8a8d0116123c1bd854d09ea1c7c37784330d9a0c3c18182c508720e745ac80eb1716191c6f881ff0b1e16fc18385908b7f08a42c8cb010e562c0a2c7c1ff0b2208a42c7459183fe0c1c2c7c7310e5a2c12284c6f5230505ae0b58e5889eb123c44182470d0d10ce2198929009a1a5c07744f388f2231a261c5611cb112d60dc8897011620442b08aba88db1a5c38f44458b4a1b84356443186ba19b21fbc3d3198d0fa60b881770366154a1e2c05b229e0fa21dcc01b005a04a21d7c911135204444aa43ad81ca02aa1cfc1111efd0d4e43688c910b90cfe3258f94862f0b1423683b8862b03f40b9431381ca0c3602980a686171b5448d8a9d0d990c262468dba860f339c11b87e2801b003430f83070c32183468e43078c3e0c1c693422999ce1f8c11a82291d790c1e2e1861f0eb901c62df8070860b00b400c820085eb191424a805d11390a1e14390ad20ea08ac785428796be3b4412290428493092414389930b360abe81f82391d750a1e44c8245045a166c7664249849240842cd90728493092411590270b3642a2124cead0b363c22123c70b11f10906328903a84370ef42e4421987ba39320cfc367033d084e046848b188107b638d839483bb15b466f41d3999215cc672419199d21bf467d418f834e33c20acc71d072d05560d9922082831fa4536413fa28a163a085c6d11bdd041e1598394818b37ec20b8efc81771ddc08a40b79cba0eba05ac1c7031e05345b9409b8c961902038c445116501be32b88f680d7039c02a80a922164a6a024c463030d009e1b08398804306c45ae401381be22fa006c607187a38f463c400b80ae2cda004c6810d0a1234320400380060024786800b0ee23c5a001ce7d001602ec05c800d1cda00846b18d610026012478a800300e20c1c18783171e36) (ReplayFast.packedGroup 6 0xba64df850906ba23f4388871903da0e740d581f503de1b540e580b90b7223bc4fe82e909c21b34373853691fb26fc0fa81ef0a120d745e788c717be02244fe854d11f92f7e1ae8288979f0d7429b8519072a45140d58a0f051126fe1598d6f179d199e33385178a2e26fa5e7c5370b65231e46384e4978b1cb465444019d92100476345e38bc617942f390d68bc7421c2f1909095f72bec76485e31da123fe84d83ff2131108e2118a6c8c7f102c84345b38fd216ca29ac0090c7d14661ae8339073914262848bcf178a36a4341835d1506365c03e833905e202f415b80e90a6a14644748caf16ae23fa5edc387101922fe45f8de51d7208c482648bfa0fe22fc81e4bd59d72102c833492d9a2e24b25e7c265178b14c46468140976f1afc1824baf86722b3a5cec239049a421c8128fed1b8a423257dc5e51b212b96572872f15f524a64948c6c9733107c2038ec885530aa47654b979d96102c84d4b958a4235b47fb82fd21192e4e18f8274935f11cc2c047cb805e007409446679e0e105c87545098a12199a154d099080a426a148c0d905220aa43e5927725122e5240cc24d046a102c84f4679935e19e440c8c64971f00e401b80029607035c0e24211960608425c5c72f1a41275e4eb8421082a3b924ebceeb082e433a10cc4dd079608624dfc9d70a2a26fa541cd9704ca0bca539cd9704ca2d1c17886cb09c9287e637898e8ed313dc86b42c7858e31820eeca1f1dd6102c86a419183ba06422ddc86113e116e636485b90b761bf618e82ee8ccf199c19c89ef06721cd44eb4667a30614c438443518cb629ca0c8ccd51a3215d40c841dd8dfa07740c842c78e5e31ea031cb3b058e0c541a880628b93435c84885e721c5156619c8d6e897312e454183a70ab116ae35384d28b3b16ac333859c87b31c346e843c981b601b21b1c1f71aee0d8c3b482ed07920f6448d43df8b4e17241ef8742843308641774a8389722a0c5df4b8983d22f225b2c9d10936266a473c8c91a460f3c08f45eb80fa36a46cb85ea9143088400d807a8237048408d8a5e8c87190c4d64871829a304c60780bd0352239a0b1c14b029a04140b142198d9608622a1c5431141081e38a82068e43037c43841c381be070a279c0d709e516ce61d872082df0f340b740618e2601821e6c5b30799053e188814e94b7223c91d498b832e136c095428b8e2a1c44145488f8032110438a87130e1e1c34025804d034502d60cb80b486e702041b946ad805e1ab218bc6d5062d032e25f80ca81bb0374719429f853e32e2438c479111d16a64c58a5a823f21c408f43b3876616a42e44b5f981e052c1658b2496bb43b487884051e1123f6189839c86cb0d9447e421985920c7410c891a96b30fc46924b5184f22fda3e3c14d18021f1a5a7c2bd161d2cde15e8bda86b71c3c1ad4b2d8576180244fc53301411ade35b889e96532e3c65e8d8f2009074e0e9856f21252c8636482c905962b1e5128e0080c70b1c0314a9f8c9a1b448ae411f86ca234c179811f1235009e05e80bf03920dfc01347958f2a258a182c2ed05de0c146ae42258852089454f445d965a1172142cac705092c3e08883b4960b039414448158cae2052581cda3081210547794b0199de15b466d4a9f80b604a254bca9f0e5e2a5a57fc0fb15792be61b3810a879b0f346a14af187b6350a577c5b30976456a28ec51d135924be497892b8e5a24aa55ac5db0bbe1b1c55a45a38caa168a576c0bd057119f633e87fe95bb1a5c5128428958f467c1444ac581922dfa0ebc6c903ad2b0e1328b470bbd10ce50285b30865075e0eb85d8958315b46874abb95761a62391c031003a080230cc019015118063918ce282cb12fc0b245438c32180430c854291e702f4479417580ea05d2050c42b0142449218ec12506392afe65f84e2956f123c46d431d823a00ca168c2d106392ad638c84e0954703f40944a8d8936312a4d7c6790ade15d462a49618146159c0d049298e5e317a491c4b112451b4e3698bb68a8726bc633435b8c4e1b4c2b2835a80c7018c8a44185830a150a1adc35b1251247e4b0832d123d18b6662862c85cf0b9c54648ef86c6139c47784bd097607d40f780329533015c5fc4a958aca2d5427184bd03452a465628735157d2a06540845708aa3da2540d0cb08b63daa4afc03d1069068e4af81a2929b2a540f58a80801b003486e4905841e3ef2453c94d1209018e0b98315060a018a045c8a7011518ce45386328b47229c2d140cb914e032a2c7c8a70b1d084e45382128617229c1854317914e0c5a013c8a7004d222e453888a8017229c0054a8d914e3092532c8a717dd29864538c448a83229c2a04a59914e296252fc8a7156d0816453820494b7229c5304a53914e2cda523c8a716a121c645388708867229c219451f914e147a48dc8a712350b3e45382ce946b229c523416f914e05ba512c8a71b05285e4538c42941f229c50b4897914e225a502c8a7222100ce453803293fb229c88049eb914e440a4a6c111129918d62d286e10c69272632b8f94905f0d84417461b86c2159c5f946018c36180456149af8c1e2b022cac02d0b29264e2588444815b02b46c0805309cd260e1ba86cc85ab0b54163812686eb229c1ba49798e7a364a103c71b040d257e5b281a492b70f2c2a647f581f605220b5c16b0fea))) (q (ReplayFast.packedGroup 6 0x184e36a89bf13fa089c30984f11d3127f675b84f11d2d26fe500823d046237aa48ed06f2182089c85246d58daa13c47f1891d1d3526be4e0872d1379267e21084091ddd04960928900856b194421e807d056a0a324c8c85b09c91b6621e86d900f9263e3298b788dab184c82544899c1a102c65342e78daa0b9a243c489090e434a4c3c3db198d256e2b0833285a31af41684945a10e121484649158c86328433083ae8977161c3408a1f0cf24382152c6d1054902c605883ff194d07e625d8a0282df256c1cb403383e200cc0fc816e850b2c1414248438e1a157c4e447078c9a1b44465870b0e1a1c1a3c2c945133e04ac3c280ab10862452136c26d215d0a962b382a48d3b1a7457949839a061cbc39a8d2891171914445495ba60a0e52375c6eb159d24c675e80f9209d079e0f481e71615247e3978ad28dd71bac64e48d3858a234a48dc72d13a9155e001855704de3efa48cc56f15b117b62f6891903d224c248bc72f1941240e18e89d089771cbc4ff42d18d8e1b2c16843dd8976147c1ee812109d117b60f585ec91fb1ff41df48ef99421cb4321488b91161a62473d11f00dd238e35c9048919f00c48a6488f857e2cda269c3bd09a5150e1ed85428973157425c485386522e22103c71d040d12ee25d895a85e3214c8be428ba24a296c21e804f05161c54362804d05e21c4c361805109ce361c6f3870b0e1e37a46f9870d003a1c44239844f1bee35ac22c888f1b6e060452482591461232606f8e3086e711e41b9461f82f6187a3f7c56b0fdd01ae68a806a8c5b15743168b54918f356c705467d9442024c5d2409981aa0262320c5b10c8e190433e8bc082371b1c08d8cc28f63198453b4707941a2db237ecfaf1f8e08f474a46fb86c20f6236cc0eb05191a9638e828c8d3b1cbc5714537845214da157c2af048a08b476646698e16260a31acdbf0c69199e94e842a8c6b1c7438d843d08e5189621e83d1051101c60388ef08c27280476482271db9180602a8b508b7308847288cfc8a9730040a681a9150d07ce0f9854a8b67191c312454b94be2b1a29bd0b51fa23fe484788cf218d05b60d1816d0db102c66588cad0005018e03180b0801f00ec00745098aae3e7a0b6c0570a1104360b6810c8a2f1a946ff89e28a13068c05480bd2309086e4b3896512e625bc4b1896d043625aa26dcc8b0e5e327a256c0bf0d09126624c841d0826101c87444998a96105420490e688733bc420590e48847455c4ec43cb8aaa156c38c8ba314890dc6385837086fb2434397891686eb14544b54365896218d215dd2a519dd064615d819086672a6c2aa431d8e5e279a179c37d1cb50aee179831d0bfe0aec580431d83a633d42b68cdc85e70bcc2ff860085e7074c68742e992761cbc4a342cb967a0e62006cbaf001a0b266b48ace853f1c4c38687110e1601dc66689ae84332c6470682351651080656a899683ef19a4201843e83df287c340828683db240c1b689168137026c7064125841e2442091c58d125d0476199874906fd0036006811d0672048c29881ef1191048e646811da306003408e85370672048c47388f482470494006811d0a6e14c40a0833906ba348c091836504320bbc25686c50bf505062b2856707c5049608e800d0a6e0ce44648530823b3234567400d86ba14240068339023a14dc539411d801a0ce40a040b1931e261c24d898c813718841158b2880e33a7c17e8ece801b0d74541800c80c716cc4ea8499132d0036006870b0a120d7436a8071066635cc17986cb0d7e1b2403182470846136c26f80b10b7219ec2fe40638a120d7403882f3096a29b403184dd0fd1018e038800d096a397453686130cce018c038c00d0a120d7436a80710c8a091c04d84df05de1b2416582c914ca190204dc0710a1200341ae86d5048e026c2db812481370d748b983cb0e1101c6006850906ba047402e809b11620ba40f7805d06ba07b42568613040201c418e409b8a1204740f7805d001a192c0fb809b053e184c5aa831d8a2e1bf470b8f0683df0d748b987090d7e1374177411d84221ec204dc509023a192c0fb81ef063a29943c583750135049629b812488471b543b043178c7e3b0a083c91f13210036284835d001a0bcc18b84dd020d0c5e00680630872145c211400d801a050629b8140824b0d7446385b9024a07cc5778316801b1c24284835d001a07cc0fd854d079e0c5e45883168b871cbc564400d86ba142400681ed0a9b08440af45178a2e170a2a1c54d08e227f2174c1f3079e0c5a0f6c05d09ba238a006c00d00c6041e21c814080c712d429b400d85d207d40f781f70a120d74031800d011a0c5c1d385b90a6e0a7c6f8827b1ca208bc1088a9080c70acc3288dfd020e06ac34e81ca801b0ba40fb800d00c632342a187e90b861a0450f90f880c714241ae8537053e14646f881ed035604fc5da86fb00c516e664685430e0d0a7e29b85b90d7245ca006c50903ee0ba413d929b199e01d42dc8c8d0a861fa42e18681001a3df478390a721de43e40678235053d1c1e5d086670dfb170c33c858721ed16e61ae853722e63e541e5c6bf09b60bba18bc91b0df90ba612089bf05d20f2c284871103ea07dc32b8c6303de1e2c4fe8317166616e411787e9152116e62ac85368b67125c24e899c87972f3c38385b2863b137c1e58a890639) (q (ReplayFast.packedGroup 6 0xcc087889911dd07be32a8ac303e205d401986d11cba3854663898703de0d7c191821f05661a046508915050e24aa0f7c2410066261c09586551c2a2b0c0f8821f125e07bc19286230c222792192cfaf1d2a08ac7de43238e3e11a41464289859e0c8a0bac6c1006619541e68cf90bae0f4c0ba929b1b520fb432f843f0d2a0b1c204866a82eb1c540ba846f051105d638686c10d721c2c21f806f23f619ac24684090d3217cc50f873e80df01dc0ba8b3304a61bac331403380de159c1b3865500662b42037c08d00dd00ce1e6836700660c945ec80fd12c10c961b885670da219541f88d850566232c1c988e70d721b0439f91730be60c921b8c5670da20d9c1b845578b9e1eb42d54551a1c21da47fd4547914e26222a2c613117d14ce4b58963093625ca284c9a113e2126c4ec44f58a9e2132261c4dd16c111b64bc8c70889b155c284434f803622f2042c08511350d1668688c30fc50cee5cc8b96864b2b6c2df431b975603ba156c68b094507de0bf8f6e820f072446d40759be22b3a015caed206d007e00e802b00621c3c00f831b020e0c94344821d0aee07dc03b86b100ea2d0492e80870cbe003446e88472322099c19d889714c21c0c92d848105590cee388869a83ef0074017803103ed0c9619286ed064a041c00e831b005e00c419d807503ef294c0fb866a8677007418d83250cbe1cfc2bb86c10d7217f4346843e864b00c410e4107803a0c6c0188107058e1b0435c870b043a1bb439f85f518dd041e00e831b0d720c943319173020d0c9600e831b0e1e00c410e857706760d3c192433b803a0c6c018833b043a15dc36086b922960e1c22685bd0cd60d042fc85e705660d1412c8b2e869f1b0435c8a8e8677007418d843e864b2f2c557820f18290c6e3878da900f202fc59e829e85c716bc3738b330bf107be72e81ee849f182c153820f049e1e4a14bc6d106c219341ec861b0c821bd20edc1db18b1085615381ba83b71cbc62a41bb83ca0c920c4c40b028504365ea841f080e3ada049c08d0c9a44d4049844f089202de05f80c91115024e1f6870d0c9a44d404686d10126154405b810d1c5616bc02e8a591666062433d85f68313112c24685f6821b02dc30081e1012615244fb870d0c9a1b44667810d04821bec59582b71b3622ec27a869912ae369c18d8e0116f60ec41e8854504b61c24286818905c60d3a0c4c31b1942163c0014143971e01b2086c0930a9219343688d9b016e333c04985490e1a1934368810d11b2369c5d987470df622ec4ab8b5b02be0c6c0ee881902861174038861112fd050e4b1849712d5043604985490e1a284a05bc64d0476369c34c40938c9a050c2ec81431c021c343269135011a1b44049805d0e3a236405b848d177e15540988b7b098a043438e84931196052c0dd41438c9a44d436385b106560f2a049c70d0c9a44d404686d11c02017450e848d08da112c05b83d919a2151c2db8b7b0926043404982410c9a44d402e860107fa333c37783b1011a0f440c4825b02861f240ed892d08ba10c43ca8f7283b70c2c0ed414387260cec0dd81431409076e77190c52166420c7b38297006e076a0c4c3d1048218043068ccf0da2028429982150f9245cc35f834f0312130c2c2861f1ee639ec7b3824d16b5130e5ad845d86161f8c218c237049a3b121a7cb5b04322e544a7832906173b8c8418239218d08664ba872f12d5085637f83390429043630686d1148e37c444f4093811a193489a86d10e1a38041d8805d143a02dc1ec8cd1091a112c23685470b6e2dec306849309862814590830b0482333c1a78601085e0f4433e8785021a10c419c833105de043c04985850c3e086422e84d484331cbc5f5409386da166410c86f301261cbc60d46f38e5e2c9a086cccf07621bcc0a181bb021a06f41c9810f0f2e1c945ca47979e76135441b879b0e5628b458e8acb17cd1e16286842a8cfb333c668818904b627ca2cccc4d05f20bf47ab418984820284379850d0dfe10c417787c9037a043c2c7837d03121e5c41884d51361163e4a389a10126299c51785991729130e1208ccf069e18040f081fd141613d40ec854504b602840a5850d0dfe0b8c65080030b1e19f426189848cfb29445a680931901163e33e8b1085c70b8c2c7836d0e5e2e422c7c72f17190b8e2c7800305c6161430fc72f1456024c58b42e3972a0af41b682e30fb61eb426a8c210ae6307a2c7c58f06da187c10c458f8e5e3e1c5f545858e5e2f8a2a2c9f30e561e1213bc149148e051a10cc72f146d02de2a783210a8a02dc300870d011a193436886990b1e284c6d382771c0230442db8ccf06ba28040db85850df622ec18d8b710d9a1bcc0228709176636fc095837d04322d6a500c48b011a124a4bfc97f06da279a4ffc0d700e507b60f6890093d327a44ff824b047241ea4ffcedb04663b12142ca8706be0a122eec64d0bb927b6043847f2469253607d882d905a18ca3dbc0eb07351a3634685e504662bda0d0c1a5034203f462446db845a1eda16dc2db13d912f65a486db175105b62b28b550a7e215c25e816c83cf079c4a642bb85762cb466d49fd88b6445c12149bf81a61f0a3fdc47708aa1fea187c3ff061d12168e691d909ee121469b8a7a8b2b16540ec42bb965a0aea420c14b029a00646f646d5a18221047fa84ed1fe5) (ReplayFast.packedGroup 6 0x409400980bd01c63d5c000817f030640447d98881009a0b52000c005210a038c7ab804100260004437875b02f203440a7834914963fb447c901081a303ac06e839a8083001484280dd0b0a05ec02080eb01c641e47ab845b10de1d943c0875d21220c6c1cd404182f6001484280dd204a16144af8ec2800b037481280cd01a23b0c07580e300a241e47ab8081000a422c8438479008207241698fb3007e190404a875b0276488c841829501de4242169c4251b2d072606e902501a23b0c02880e31eae00148458041084a004c36486bf0b0a423c2fc89f90bde28f430782c70bc628fc0228dbc8083004c05e817b02fe060c8088fb311d213747a3400581a23b0c0718f5701d641e400980dd204a161406680bd0b3e01040bd817f037a40448448641110211dc04c833d000a0b4c83b404181a23b0c0718f5701ba409443687a50f02072402083a7210e422422b872083930374812859f01a23b0c0718f5701d641e432088ec8083038c7ab80130d7e1b2c05c8e051c0e010401f90351f6603fc34b41bd830615da068c0dd204a0194066908708f217f407390790b56019406840dd800202fc741400189d6000484280dd1d8633ac3a78105a3b20aac84340dda10e000484280e31eae010c22d84eb0556201c55c92530629000601d800081a33b0c2c2873113fe3d5c073822e800313ac0098001020a422c27e90871fda36fc76180dd175a409489d80d0820b000428680130d7e1b2c28380130d7e1b2c18881050f510346939901103920d22000c0bf0172420c0008f5701a240940748a1720f20a4c761803720f202042c280cd0d26237a068d083037a03443db8ec288df36fc84540d180023d5c2c280cd006e0374068908a8003161406680e301ce03947619079204a037484580d10002036206ec67b210d03462cf92c90819004e009803b88f2421a009c0d11eae13ec845846f1d860394812859f01ce41e400985f31acd004e30f84eb08fa42140688f5701ca40942378ec3002602e47028e07007200ec7d99035210e13cc7f6850109fe253206cc0dd01b111f627d908b08de3b0c0688f5701ca40942cf8ceb0eaa098e3b68b0281a3098c05c80bf002603448128a1720f211bc76185850c821faa147c4772111098e05c80bf002603448128a1720f211bc761803709f6422c2c2845308ae116c8449085182218bc131909108fa0a5434887310e9e1f1433a872f1acd098e229801308ae422422d9085074e13d48088c110c5e372c05c80bf01a2409450b907908de3b0c2c2863b20ee0a3c135858f04c6184c3dd458f9c0a381c1a08385210503462378ec3006e13ec84580130b0a167c20687510eaa1d64929876d0f0203448088599210a163c22984570d19163e2c280cd017a388404b84a11f6611dc2c7459988de3b0c27d908b006e161420687590f021d44929859f002602f422d886f0ff638842cc45778aee3eca237d08701c63d5c074902509f6422c00980cd017238142da908500a211bc229845721120e9c1908c11192213d429d901102fe16dc0ae80f101ee19a47f68501157916de2cf8179236511be23c80e9204a038c7ab84fb2116004c2c280bd0e42209c412922d1572494c7108fb3062a001c1f984eb09e211ba18ac0e31eae03a48128e211f66033405e80970cfa05ec0bf853b062a40422dac0e9204a038c7ab8585019a116c0218721104e2094916880124a62f441df88b5012e3fb42648fb302f6370a27dc013019a421c2da8f5709f603ac0749079204a16dc842845b0086423c34a830f104e20949168ab924a60aac33e84eb0a76292a2dbcdbf09f716d47ab908708f2004c05f80b91d8617f48128a1720f213ec2db460d89d60aaa007d079206a003c9558ba689f702e405f8013210e16d42fe9025142e41e47618f570b0a184c22980130b6a3d5c22b908908b642146088321017202fc84385fd204a285c83c84791d06381470384fb0d9a18f43b190908bfb3d5c76184790b0a03342fe87a1104e183484285a109420344229845720221a3664b90888cfb033405e8e21012e1ccc2cc460d88f2116c6fa45b58b0a038c0738ec320f216d4009908701c63b0c07290250cf6039c83c80bf0eae47d4306822f0fee39ac841467b89d613f42798fec8c1b039c30645c381c63b0c84383b101ce41e423c8585211e10a411789810eb21e042e18e1c855b11f4156461f91e6004a2dbc585019a423c2db8695185d004e00980bd017e42342cd9025141e187c7ab465f8c8241e2009d08d00263d5c2ec861f2049190613590768c3f03b483c80e91d8611ec2c29077137e184e93b85b68bb3020423d8585019a176446492350bfa3b0c075860d8be641e22ecc60d1d8603ac2ec460d88f6161406680bf0bfa209c42784a1094e114c22b845b211242143ff853b0f5517f62c292770e6117d6345908e8027004c84645f38d2a423a007cec30f5e003c81a45aba4ee1f0c83b401381ce41e423d85850b56039481280e31d861614066801301ce176683c85bf851e41da2dec17f202116de34987168b6b1dbc8474013904e208c93b8013000201b22d5ce1d211d107620e908e8b333ecc2c7c577211116161fe8317210e0ffc5a390848aef05ec0bf901101fa3912237c7f51fd90dc627e8fec864716d410e40d98f3a036472a421f8672238c8b940338482))))) (q (q (q (ReplayFast.packedGroup 6 0x47641f983f90022178c0c7848d1fda13f4846804106624092059c0b3029e3b0a059c0d50292421c0038fb3007e13ac5d6806d016647ac3a89253035640440c08e2d0f22025c264853b08a6061c1f181b58f822f02020c0071f66060c2cd8040835713ac843814901aa001c7d9803f00da11e43a791d907e600440c78fed035e023400081ab091a236a0d5d08708f213ac0038fb3007e0354036874f23b20fe42f1908e831f2eb489d800109e629ec0bfd02502c3084c846414f800201fa0a4d087080e11bc18b4139800e3ecc0c080f510e61d3a099c45b210a114c0038fb320220604000849704163b0c3f98267026306a400380010292377c0e580191662158416a412f81e613dc2bf8a7a825b1c14574885c824313ac27b8b431fd9040667587e70ff503ee095812900b21d2207bc48b109a36ec2298f5701aa128206cc5f5212101ce1b182b880a7114c231828f0941010606788790e6100ee3b681c0801f1cc406788b6800f01cc8458053000e167c3339024800f04048468041210a003c7028e07000e03dc7f6803b01b103de02d80fb223610dc5cf812d11561bc416288d309fe20b206cc07321160364278908681b3421c039908b00a60ff489f80d90e9e03dc1e48ec281ef4a74003c0732116014c1fe8001204a037c00387e5210e3fb4278847901b21e740e240d9a3b247341f980110271001e8128101211a0104842805b00e6422c02983fd1d86048400380f71ead001e06f800101120c3422984632112021c23b84a1104e209493b8ab9081a2a84003903508764a6c6be9079112e03648414121a04a05ec7618073211621b43b69087175a13ac100410180e6422c02983fd0002164c23d812102f604047f687e51d86036c09790250b2e21f43d087a524ee1e043988aa109423d5c81a84530c0208ba097c001001e04047f687e501f60484039908b0b2615ac020908500b6381470381950316065c21b81a9173e3d5c8088131115604b416288d3036a10cc40489c307d60e1429e846121110406039908b09de04cc2c9856b02010486039908b0b2615ac020908500b6003c88d8fed09de040628289b481ef003c55185bd121903be1318828808303bc761804d008103be03983b100a60194216406b9d860004703927700d501ce00080ef062a01cc812908519d61d543b685a1160501ce81280f700a6109476180df07fa000470381010eaa01ae39880731eae08bc114881f00d504060bd876d037d03de0299087084a3b0c02d902501be0ff4007800102522a8c078810101f640447f684f309d613dc84685870a7603dc8f5815d02fe3d5c5038463141103de76180011c0e1d5439880731eae08bc114812f04fa01aa077c05307fa003c00080f7210a016c2128ec3210e03bc2c58129223642340788fed09ee252c53d40ef91623b0c06d908702f606540c58f57202200dc398874f0ea205e49298097186a114c84483a71b56047c26180ef01e23fb4242815d1926423207bc0f7253a3b0a07bc00f0002036c675874f239a05e4090858b0256072c84681a9034e06ac23d8fed20220bcc841927301ee4aa440e836b12fa15b40b0412182f606540904053801e23d4029412191723d5a029c053001e14e2029d08b001e146c696908b001e1442022c64d143a01142478d6f16fd003e84381bd00a6422c2648001080e0c6c27584b7069203ec19e859f0b26409484691e9035a070c21b85011d863d5c45281cb062600dc169817b024242140a79089059e063c0074349863612dc029908b080e06f428386e914d90cf6029908b080e06f44c6431b80a6422c20381bd0402076a189c2ab0086116c47e420189da13c48468aff1fd906f6029842b00a606f421340538992000426e908500a608042298313062b204c761431386220c4a029c31508a6014c031431589ba421418884c900022e1c7618313807a33ac3a8876b077e421a188c3ff210d014e26e90850002116c7ab831300a637f405442018a5e080426e90850002116c7ab831300a60c34812817b06224494761431181be4ad467543098eda16840e04307932a26ca16ac5870df24232169c40f1a261cc214ac12b024e040427042939d86036c0418e051c0e0a541c288cb210641e4149822f11810a5602b8001103e11ac81a8bf920f21ebc3f690768513012c02041c9a10e2f1c1fc90890612178a0e1c053032a00348a941bd8002082a0dacec3006e016c2758e0707520eac1d3868f2112421c18b8b6922a5063e02d838b0511053e2758e051c0e1ab4844813b9a22421a007c08d210e016c7028e070a0618cc334800f08a63042077c0fb09850266133809881c7147438489ee81bb03546a3809681a305ec0c0818f2021033656f8fec80830004892402388b60c1a002c001114636fc84290111f6603d40be92c1211a421c4a280df000a05240da8013a106235483b400582fa13ac155880b0eda070a000c0131eae038c76180e720f200048468005204a033483b859b08f6008c3b840138002423400290250b361762002c0e901da08bc05e80bf141e3d5c04080e91d8600dc07690790002423423d85850b7e2302000c58501ba4094002908500023b0c01e883500263d5c00285c32109004e002908501ba00047618ceb0e9e1ef40209025002602f40bf81bd2022422408481730a760e8a000c04101ba) (q (ReplayFast.packedGroup 6 0x264225403b80ae000423180a719e60e9c70383e511ae18a2011c05700024484008c03b1eae00440258055211a422c0038fb30002421c2768023014e114c231908505561ff445a402380aa4234845908709da25140038fb30046404407a803b1eae05ec09690850092118c2c9857b0a76423c3e085e30bee26e2008c055211a10bc0084055812e00ec7ab805508ce11947028e07228d01560038fb300763d5c04b8463210a32cc23384530046404407a80011c0a381c02a80a502f602bc0cc902480ab001c7d9908b099a011c209804b00aa3b0c81a8ceb0ea21dac12e83c3022e02ae0f5874c812f122c0038fb30046404407a803b1eae422c0008097210a02cc05580a902f6007442e84490ee614ec43940b3800e3ecc04b90850916008c808803b1eae422c00080b3003a012c2248ec30a7610645b58213204902ce04b90850916001c7d98023202203d401d8f5721160004053817b10ba1dcc0bc80af204a066c04c88f10b0102be0038fb32116008c80880f506a502661b38e0510b1025e01d8f57000238146798dcb1822281c1b38858804702340008023211a122c040c1b311b5008e01d8f57211610bc0038fb30b26020404b818d204a037c0e087a10f4a48143c08bdd1fda06bc20e87f90046023400088da812f020401d8f57085e00448458593000e3ecc4bb8463210a32cc2668a4c810300ec7ab842f0022422c2c9847b000e3ecc0bd897708a6118c84284cd0826020425088270f9a2b6c2934081a11600ec7ab817b085e00444bb8463210a104c0038fb3008e114c2c9847b02a202bc06f80e1204a41e4894929b1fda41dc81a84ef03a219dc259818480233b0c06d8010807700ec03c90248077001c7d9803b00ff40440c0800e807710bc03f803b0102423203fd08b210e101c843908b000e3ecc007817b030240448948fed010242342c9807e8103153c245913680ff13c423c8485025e20f4395852480f3001c7d9805f8306003a01dcec3019e00468459089000e3ecc7618039083e164c23d806d1ace1d3c8ec80230022421438290868047422424680d88023422c2c98ec3083e11ec0038fb3007201b43ac87810942114c3ff853b1d86422c20f80071f6600e4036874f223a164c23d8d67210e13b43968578801f003c18b8081001f0044011805d000e3ecc00780f31fda03d480881af00be00fc000908f00f2449c1fe8425204a422c2cf803b0d161a5484890790632422404c82b880770044000802300ba01e484384252116449c01d90248047017c00090350046099c13782b920f1008e0038fb3007e00440118051000201e48938425204a422c2cf88ec8047017c03f8ec3062e1fca007c0232116107400780819d861fcc133805f0cbe000415c407f84ce000415c80b2801f0044011908b001e10740038fb3007e421c03f8453010204543b9877b02f21e0c04b908d09da164c2914097874e001c7d984f51922404429d87908103421c011908b001e0234000808109da13c48468fed091606dc46d408180be008c0078011074e01fc22984c90102423c3e880970d161a548489079091a112c1e88e5c812f421c23c80232116107406a84a7104e1f3437b852481031324845849b01c501fe84384790046422c007841d01aa001c7d9803f0002025c3b2878109421c842c9817e801f008c845801101aa001c7d9803f0002422422b80970ebe1ddc08a800f1d8602041fe807e8103001c7d9803f2116422422b80d5012e1d943c084770942143c09d400f883e003a011c0071f6600fc0118ec30102422422b863f001d02060118ec3002203540038fb3007e023c0209087062e062400787f30e9e1d642298267239a1e049579025010202ec8468a7b1fda2d0c09840bb800e03540478041210e06243ac878108f20e9c07b8155026502068128041210e126c065908d09163a0a011cdbf00234214188908510de1d7c3bb922d000e3ecc01f80110996008c089908710de1d7c400922d0eb6116c040816507420aac12183c10e6e1b840f185ff05822f32011c0071f6603cc07a8fed20222d0c3069086802321bc3af877701aa00fc01180110229017e06a80071f6600fc0a4908b00be421420984cd10de008c3af80110175017e0a4908b0d1203540038fb3007e023c843840708f20374229845721120e9c01d9025031e372c27a832119220cac80884e30a76017c76181390311017e1d3805f01261f420c7d08708f2422c3448001211a164c6b3820b1d8500ee06a859f0efa00ec414416588f205920a4d0870d12001c7d9803f08f20524842816588b60ffc06e414982920004212807e82931a240038fb3007e3b0c45c9085062e1cc4007874f0eb2114c22b87812112010484380cb211a05546488133a02214ec09c40cb81aa11e425387f9090a40947f68adf020604ca059cec3206a41e43d78798809302cc2318001140e001c59a800100ae118c1d383eb2116023450380cb211a164c23d8149036a01220a4d08d09d6001c7d98e050a7605940b4867714be09dc7f640cb8002118c1d38a07011a3244065832a816702cc5be852b159d02ce843805708c600045038cf3074e13ac0038fb307fa10942948ec3211e0fac01c80db08f207c4036800b0e9e03c48ec818f03923fb427e8168808313ac046800101660ff421290871d86423c39884790e9e) (ReplayFast.packedGroup 6 0x3cc0059089210e0e9423f8005204a021c00a8bc700461dfc55c92530e6610ec29d8039211a14f4808803b02f606347ab803f013a1cec12b90768077001481281a707fa171c0b94039a10e002c84483a508fe3fb4008801507f6008c3bf8ab9087618bc2f08039091e1a1a01cd087001642241d2847f0022008c3bf8ab91afa10ea011cfed000e2c7c7d94015800e01fc7d940139fda421c0059089000e3ecc009831700fe2f1a009cec300223fb484384eb09ee42342058005204a06b40038fb30072002c8449087074a11fc06d806d0e9e1d648ec87bd0f02321c399843b0946196c29d8a1b212100467f68453000e3ecc079800b2112421c1d28005204a021c000845708aa3d5c84280570cda33cc324817b0336404400880db01c23b0c83c874504f2422c83b903509e244fc0e880148023001c7d980f3210e0014812800b211200443bf9205238e27b40ae853d211a06b4507848f21220a6c83b4011800e3ecc0059089210e11fc0029025163e13c484587451d860c5c01c8292800b004400980791eae421c0028da9062d00160059089074a49dc91680df000e3ecc47b800510963b0a008c0110b36037c0a24013a10e0ff403c8f570022166c06f800b211200041d2803b210a004c84584ed11ee202c916876d104e008c436403b801642241d280110b36037c2408455020212847618827000a48b447b401387fa01e47ab80110b36037c000842500d61e84413802303810016008800709da048427b800521150046005908908ee004c84180df05320044845800b1cbe4222011c17b00a6281a009c011211642340059089000e3ecc000807901be167c7ab8089112e42440098ec30072040420f840d1ace42143a787590d22015c3a0878120f2014c054860104ce41dc81a81d104c1004e008908b0002423403c8f570112225c8488013210e002c84483a5211e1a2c60c922d104e1df2009c3fd1b5100460089087002600ec84240138022421c6df840b1d8500460038fb3211a0044761803901ae01b43a78179239a49dc0059089210e11fc04380791eae008c7f680f3026e488c00981b303724044841836b06ed008e84680791eae421c0038fb300223b0c01c80d700da49dc0db80138112002c844847f0002236c24780488023004c008814e8027002c844908708fe0e9400990850046209402083f5010e037c5fd91cb0d12178433288832121010600988070047002c8448ab90eea0e8a009d0870016422400380231f650046843800b2112001c7d983fd00260044011c4eb09fa2f1c03f8fec80270ff40059089210e0e9423f80071f6600042128ec3211e037c01c806d116201ac3a791d907ea178c44b90831c5e41da008d0850016422422a80df07fa421c8478011202206cc009830f104e20949168ab904860e8c2f1853b1435004e45880010d162adc84840119162002c844845501be001c7d9847f000203d40be8011055a424444b8012802305f406f83091051002e0038fb300464094005805f1ead002e84380071f66008c8128055202205f4041804b00820044229800b210a0234000808111b606e414c908281030ffc23c80df10be1cd4432405580820004046808100970044005908507fe11e4011902501be114c0038fb3211a012c2cd81c1094205f44139011245a048415540418022002c84283ff08f2008c81280df08a6001c7d9848b08864234025859b038212840bd817d10464044242912d1fd900460119025001642140038fb30002037c00880c908ea122c2469087211a012c84883ff0b3607040bd817d12ee029c8088ec3003233ac4bd80ef02e61d3c3fc853b223a19842be40118016421400880071f66015402084eb09fa421c7f6847907fe223403fd13d163d010684380411d862c244bb817b08f20154011902501be001c7d981552022067c07a85610b1206e4009404188f2002c84283a1008201542b58023204a037c0038fb3008e10bc675897b0e9e47640bc82ab0dc20554808808301ea05f421a815d06ee1cdc87e84b1057e16b48b340558046409406f908d0b360714025d0870f3a010400590850f4249dc6758ec3245a423401190250022001c1558121090a00160028fec8083002c18890848047421c005908500463b0c675927701b601047f681a908f2023400088db091a0126848808520ed01060208049001642140118ec319d61d3c8e6800114f60582024c0071f6603c407980cc8083002c84280410e9e33ac0118ec2808313ac00581052109008e01182891ead008e0038fb30046034400740238046023c76180cf1d8613ac00590850022001c7d990871afe050c3a791d9239a22344a28b1f06e1008e0038fb3004601fa01dc403211d008e0118fed042e42340038fb301e6002c842908707fe11e453d84f70f0e203c446400b8022001c7d9800b1eae0104843800f01aa060c0c0902520221d14761831702861d3c0118fed090a085c846402382062b7a005c3a7000e3ecc000804908c6015c053817b00463b0c01c803b07fa036c036875104ba002c1f584c9022a03cc07a8fed16864042005c0570002118c0538cf303e2002c02a8dbb0ac2012a02ac03b07fa008c02490871d86036c035887b08f2423c02b800108c6029c245848d211a05a484885e30bee061c34581d30c5e19c2025c00108c633cc02b80a7074e))) (q (ReplayFast.packedGroup 6 0x7c27581791076144201fc12b1862282c73081751b6900f63848339007a019c1a7803f0a8601643df403f8e1200f403382eb032a158c5ad801f067245e4367815f00d207a400a896d06be035c01f819e80d3057c2b181890219019e2b18e36807b1b3c1b0837b007a14fc42b8a9508d6443201ec01f06c2048430d819516b6034401e815f007f14544e7803f13a500f606882bd021e45e438486cf06f622c408981cd0ac6007c27583610112048430d819503122d6c19c83270e02067c41781ff007a005415e86e51fd23ae40b481350fb21f4c09b878f0fbe083403389df127a08544ee4067a4ca399441c806700d218741d983df0b9617448e889d30d4e10142b884f8807b1c2419c81ff021e2d6c19382c71252079c01e80ee81a3043c1b081210c361c242b1819503122d6c00f8339064e45e40d48701033e20bc0ff8b0705ca1f643c781ab058e24a401e80d0835725b44b8861d1aa906a61ba815e832b216c8bf415ba0be00f6384817b1d7200f441a901d07120e4c0ca818b20ae41347a7900f02b6411a0d3c97312da13044b7411593a2275408a893a833f205436187011b2a365a0cec2db125d066642d8dc0831b052c2a5801910e10606140819882f30d84152883b0301048615286c319d9044646382de803f007c6a78ad90e5e2b5a00fc74b003d02c63028250803f007c07a405b8caa0d7c3124029824245a200fc25b1a9e45e4384832712ce26e437183390176083c058802900b6076c00f81791b2e063202dc36912ce38ec4e0880d031d007e3848327067202ec00f917912ce02c46ac87d90f461e3c4dc86e3041e00a40ed8611076217344db805b0b6627042ce89ba80b71c245a3917912ce076c19c90a700b63a1c2078fb680b70da402d8127138203f41b68673026d02c64dc91790e12259c107801f12120ce405d81db021e04444d180b122f2076c111833a831f0db409b40b1968e36a403e84e5017a03a445980b0831b3ee42098fb483132d1c6cb84e8803f1d2c00f8d4f1371061e2ea81fe830b07a41de82e10fb21f6c3c7855682bb1274546414783d2057200fc01f1a9e076c3f48b470931007e12d801f135d050605f82b705b5007e00f825b01eb270439789b4803f353c00f40cb8e7a0de40a386190339007e00f801d00f61fa40ed401f828217840c281db003e032c2b2851106c245e407c8b471b5203d4132822311fe083c5ab8b14828306140ed801f0196159438c814116f2221c0624141830a076c00f80cb02820312065c3610d9e091c54f85eb0bf603141f18a430195007e1b091790e161c34389801f089e17ac18386b0830b2e0c41741818e2617ac380417f8cde0a320bec20f065200020bcc2a908021064207909682e71cbc5fe416d8e5e33720b4c32912b10596687872d1a15058e1b68b2282c30444484415d83ca2d4a0aad26312f9053e2c68b5a81f703f4472818b01f505261078964828b05140a49023047e409a0a4c22d044e40a20a2d01b203208cc81041439be2258a09dc3cd119d00a615e8816802f00a400b81fc82730edc0af4137930a1cbc4be41338b720002098c29509d104be1ae833922e609045db412d8dfe0772090c6bb1109046e48f89a4822f01ac4c388990482282c89841158652093a089c56507b904160fd81f2820708c414840278172009a021c04302c90406385870d003e2d9a07bc30b08623bc411a909481eb099415a40e185c62b9a069c0e107ed011e0f585a7057e09648cc834705ba1f643e98047063e1e9c932827304e218dc31c834301a6060422c82a10906490a003cafd000e20fa077c61703d217446ad82e081c72ec45bb40e187a6015a06fc7d90f1e145c0b340dd81ba29c453440dd8c06182453540d9806e00f47bb40d786be2162068c6170ba1033605d80cd136a270c4be89d1113a0d944ea40cd8e6a0b944de89cb13ca223c3dc899281970d84012816c8177017c4ae40b38f120b92057d01503ee40aa053cb93106502961168e74813b3d4c7ad822b1cfd026639390528117032405e81ad0116291204bcb07152629f40f58aa6811f0b645798b7503ca2f0a00ac5ed002902363a185c5099d02266078a1902c5021e19386eb13b224946b791730e1200341ae84b510ee16e44e886bf0d7614342978b59136a0bbc4d2822f021e12ac15184d110661e3c18f891b00b2078400689251156090449d87b3139e22140f98997023209d4486408595e20f6c238811a81071bac10c40818e5e25d203fcb3b06ae452407e80fa80f3267c21c406d844608ba035d1730e121aec374859115e214c202fc72f12a1015e32682cc80ab01741f3852f1b99014e7d68fbb04563a4a025c72f1549001e0038afc8093088c820404184ca1b6201fc61d1a0900ee34090e28073024c449402388f227f200ac93d12a60794493401390921c5a008c7ef10a229e2007c00117da1722005ccbb218d001e330865d15e900062c28001000a40940bd800f1eae004400380db0029001e00590890026421c5e3880f0eb20004002902502f6003c7ab8011000e3ecc425801584aa3b0a000c005204a00440d480010395004e0029025002206a400081cb09d60014812801103523814703814d16860b444ad82d48023421c002902500023fb4009801109ee42342c5817b087a003c7ab4011802600440038fb31fda) (q (ReplayFast.packedGroup 6 0x440a08813041620140238683002a059c4818605016241c48318faf041e097a008c051006600a45ad801f09d645e429985090022019c02388f30446016c2b9806113ca26b41078bd680c3182c5b2405b93aa182c4e840118e1200a428491790a660ce405d805100662d6c00f84eb0022011c02d8060802303a447984ad044600444ea89d1041e198485640478416011a033c0670c0a182c4ef406793b6185c4f2405b80ce016c4ef849b1331019e5b289e480c325444e889cf00b713ac5e988630f72214c10d40538ae626c2027c14b0a96282a019c0330332013c019856522f245a435a86bf0d761b9c55f8051168e082c1e380b90446077c28f405188560102027c0330aca0d84027885b09c21754030404f806606643848339119e00a401986b50a7e36ac01985650d9e1c2419c81ff01ae233c014805d0e9645a435c86270d021ad429f810f06c2238c13d827f040607540f09179003e13ac0448b5b00ca0fc440280bf11e6112c2a9804f03221b546ee82331eb2428422b899a809f2d6c3848339064e45e4008895112d61ed40b240338e120ce40198051087a099402783d105e219bc3f881310d6a138a028c03300a2014c384833900ba233c014842b07cd014e178804080a300cc384916913221af435d915b05d500ce3848339006618b45ad801f09d645e402886f91322016c0338ab500a5019e83790611d761064216815e80b70d3c05d843d102649840268d97253a02fc098874b05e2087416d87190e3a05fc48e80151bf201a2029c0bb03d2059a028c709067200cc3168b5b003e13ac19391790762014402d838d070e019c3a5805305e20f5c046810f09be049c07f80fd069a1b3c05d86f9026e0abc93180df067e091c00a80cd1305023602891790e1200a402d806707262d6c02983d71a56007c19c80330c5a1d2c17880bb011a026c0a884eb0df20ec40508845014602743ec878f22c227142e689c68147007c8bc896912d5028605d87d70f9e02744b685cd12dd027605d879310a624f41598982811b243c485891112462402029c74b22f21c240338051067200cc3168b5b003e13ac8bc80530df2057c0d4851513a20fbc107909c80b7016c8bc80678e96088a02dc14f00a31c2419c80330c5a2d6c00f84eb22f210f44208b4700a2082c3a582f102821ad489380bd01d612b4111808d06aa375c1b48067051a1c64271810f00b602740088191047e1b5204ecb5b0e120ce44a881e91a05016e5ad91690dae1c2419c80330c5a007c275832722f2016c6fc895112d6256415e87d30fbe0bfc37c88ad13a1019e0198b5b003e1c2419c917900cd02363849179044600cc5ad801f06720dfc1cc835f00cf005402d8df900d2254202dc91d1fd213dc833403380b61574019405b90b61c2419c805b003e13ac8bc8c7f00522d6c2708abf09c6049c1a7803309720cfc505806709c613ac3a582210a8a23cc4094067867e1b3c1c6824715da0cca02dc939157e33042714049813a012473982391e95012612280a4808f2014435403f845a308a01ec1ad19e100a63848339005202ea019d211003d00a638483390066012401e802903fd00f6024874b0066011c01f803d131e016c03382b70141019e8bc870904460e1c19c801f16b60054275832715da05340338fab20ae40f47f482fd129101a608a896a80b7263c3a58033008e00fc01e8e6322f21c2419c801f16b60054193805b00cf019c4a481a680cf04545e4850f0fb2269c49b86b31351016e5ad87090672019c0f28de71f8a08fc7ee40498066011c01f803d16b6007c2758709067245e4288804900b61d2c0348fab075e151c1f7906680d307946f38fc5047a089c74888a11f71019e7d5904d1bce0a9c321405b81f20102024c26500831fa40af4033807e00f4033804100b6210c8b491330e120ce409d801f09d6144432b804900d214b401987e90cf23f6a034c0c502bd016e32b8067008210ac024c35f0e120ce421e83d100b605fa020c65706be012421e8041051a03ac05040498cae210c023803f007a007c275858716f20122029cb5b003e13ac37c895480932d6c384833922f2012402991688093367c0f4916912921b9c1d7820f0c0a0122029c6e716b6007c275917900d207a411182bb00a501a600f84eb0df23eb2033c65706be01864719168808f00fc01e870906721b3c1b0856706f6019c0238bd91086028c1c981a31cc22342023c03d00ce159c8bc8709003e13ac1b080890d9e0dec30d803f16b60ce41938061002a04dc15f91990fa61f6c93287ad1cca01a42558047127624cc49e89410a1e1b940468d7a808f04dc0b391990fa6499473287b9057e1114023874b13c501a64d38937008e26aa030c1ff01a2367201fc03d0e120ce409580670d9e00fc03082070ace03bc193801f16b6043c1bd80d1094a20bc03485130a1e32d2030c6cf1b6a028c4688e1107260182034c709067200f4103812b0ace03bc03483fd00ce1b3c1bd810f16b6007c1938b8301b6272406840ef825610f494e81a081b71b3c3848339007e04ac2b382071706219c0bd8eb902b62d84235846101e203f4835900f1022036c23b90470712235482b40d183ca07a43578a7f177a2d22034c03d0e120ce409580670d9e00fc2b3801f09d614441e28d970e02272400a8eb920be056c20d907080cf) (ReplayFast.packedGroup 6 0xe4c02b86fb16b609244d289e110661e9c04889971386354c4e84057848219340eb83ed00b20bc411d86bb22e62f6c1c983270022177c21283b11be20384111850d00ae09245ad40578176269442a8f87076900d602c80c307da0adc064888b1be2038411182f10022143412081e100ae0ec401a838724ba00945ad80bb06fa004c1cf80010292240a01ac05904b637c407082f10482282c32680c307da0adc064888b23221c7438981d70446004415186d1101a01e437d80350dfe2d6c009825b0176024409b86f903762e5449940798c9a030c02c83ed056e0324445824103ae203402b83b105e20784008850d054605bc1938081017602441be813703760e7c49b405982be19345618df100220fb45ad807907060e1c8b98d6f04461ba402c88e280f32d6c009864d1586004403c812d22e501e66f888b10c9a0034561801107da0adc36886ff07260274042853108da022c064888b143a01e4108876700ee22ec41784690256025439e87530a150256339848903d9022e3268df10022003404e80850c0e0fb41c686ff012a1b1c2eb808b16fd025600680110c9a090404a8a9d1be21b440eb86070dfe1b342d88b7e813b024c44983ed0da219346f88ac316b6004c04e88bb071a09041c980110dfe0adc303822300b214ac59c850b0e7a02342b48ac5019501662988cd109b21be402c8b5c813b198c1c381008117090432681d70da21c2c17a8893048e117c466407f95f601fa02cc0590115026e326849516fd02665948b1905ee020a042c085022d025600e919116de0f34318408d879644d42ad408ba13a08e477f408785e2034c2b440818a1a046c54b839f03f101b60b68cd280d7180457040598822100c77b405180a24a4a02ac05124d5013658c837c807b0ef40f48013030a1aa435585cf2272134a009c0130a26004c8af403b86ba2d6425a401381061bac193803b007a0d7402a8d6f0b72021c0a084b5100a0c7410780131d9e18140a940138106015401e800d002214bc1938d6f010e21d435f8b25009a0c7410786eb06ba16e425a8141100a08bc1c5803b00b2090439186b9025e20bc1f580a902f60ff412680d90025013601e8055096a0c9c6b78141100a1bac43b8b5f06ba16e4041834508ba08dc126804c80ab020c196832e809b0be474c403b81060cb401d86eb064e0cbc05d806b1ade231443a800d06ba0d8c4588087020a2d6435f82ef00da043c08c82a306fa004400688750d7638041d8852f0a1a0784174872f1362268405384d4807b02ec01dc03b06521bac040403b86521bac4b540378ade15d45f84035898e1b442ca8adc802720d4813400986ba0ce42ac8132800f09ac1379044800b09041af91731ade1aec0028007073a00241e88cf900ce24ba004c241125e09046b78df122e61aec002800706be0e740098223000208a411c827b00123bb434589e48027088c00085e5125e08a411c827b00123bb2003cdf11ade090401a8223009a00448b986b90d9e001401a803704f6232c35d8d6f0482002429a838b06be37c41118001000e1ba43e3803d07fa00ec2f28eed1ff642dc8648f7104720bf4009403b86be09046b7801122e61ba435c8035006e09ec35d85350d9e232c01e803b13cd00f647a8cd109b2275c25d403b86be45cc00882b1000a00d401b827b0d721b3c465803b1be21ba43e386bb1ade090400485350716088c00388b10d7e1af401e83630b46262c05a8d0916e500f6008852f07fa0004367803d164a2e6c3e580fb0396022c2ad81911eda438477480cf090e04f201ec0110a5e1b3c1af88cf13163f241d783d91b6a06442278055172a1f740a1403b8d9e44cc1ec858a806f35bc6f88223048208a44974035800e00148b986bb0d7e1ae43748df1002235bc367824106be099c07487450f8e088c1f8929d00fa0bb467c83fd0a5e00dc1c5803d1b6a00ec3258681001e00d41098a8109b500d63408001006a02341168942811b05ac04c8c0c807b000401e91450d0a003c01a83af1f463f3436d8fca80770e2c00088b1038e1bec71c8587032211d45ca90c520a64334869822d100500de1f88282806b15448688f711056435a003c43d1be235bc1118007045209e41174007848224ba002c005006e03940038d1b006e0d7c6b78df1006a088c00291730dd21f1c35c8395072209e429b4007806e00d40468d6f1be2088c00291730d721b3c120819b0302035c1148007007500de0288d6f1be200d41118001011a3bac002824104ce3dbc01b80cf009a0e2c86388b1013605ec0e380950a821d6c23a8c8881374514342800e809b08bc497403580a200440028745219e0d7c6f891730dd21f1c7fc8d6f04ce088c1f8929d087a000482a8fd1187e3dbc0e780f321aa23841d0836e800b0d7c133839d20560ac4002843d224a3dbc01a804d0f3e3f42002cd6f1be20d7c1ce8223205600148b986bb048202345ad8229041e09ec4ba89730a6a198401d408d811a35bc6f8822322e61aec1208b5b13ce2794114827b0a6a278c32e803a811b3bac6b78df1044600041338103217501fe7678f010bd23c2a034cbb905c9018686f85e721a5016e38d846b19ae069407e84c280a322a439788ae808f02ec9318136806705544a840298ca20acc142401f804a01fa008c74b0e12014421e806500662d6c19c832722f2)))) (q (q (ReplayFast.packedGroup 6 0x574605403b807604147678e951d3e01c47788ed701e6206c23c829d0206014402a8a8501d236b201dcf011d3a3b2477782fd0225007e00f8ee6801f2b3c06d80110a5e35bc2b283611be2022401085eb0446003c00fc0f701fa4352007c0f7022d002e0d2805b15310026567833500422b3c2ac8903001a2b3c6b88acf0bc2088c00781070a5e00240058685095a030c064925d023a2cec4028897159e00048b9800500c21af415c822f0a3204640e5819701f6013a005c107159e14bc00f868722e61aec0058acf22e61afc00b852f06ba00ec25a8005164a0254214830508be24d200fcacf22e61afc05b925d000a007a005c87f0d0d0026004800a801f1784111800e806f00dc44a89d8806f15d40844009808a01d4039806b0012004c0254009959e21dc2ac836906ba0e5c03a8083072a03b4109804d008a01cc0358173006e0184004406b959e21dc03a836906ba0e5c1ca80ed0106084c0268045006e15645568c0d1812004c0354037806e1b746014045959e21dc1b4835d072e0e5407680830426013403a87c70ab2088c5ca8119008a01b2026cacf06022b3c02680d306ba0da41cb8b2503162974027404d959e0d7400680110a5e01cc0268acf096a2b3c1b4835d072a033413d886700de0484567836906ba0e54006801107a201cc297822481072b3c1b4835d072a0034008852f072e21dc08f813f1a1201cc04180d70d9603546b98b25060a07d40944083959e0034008836906ba0e5c08f807310ee04fc2978127077212d48b88acf10ee0d7403a87c70ab2088c1b480830009049e567812186022c92041c01301060464290411f959e01cc1b4835d072e01dc1ca80ed001a047c15c882f10ea1afc25a803b085224d4592411f959e0da403b8301159e0da41ae8395072e35cc592827b032e219a039cacf06d20d741ca839701da003400b8072823735bc56741198232246456b41198ada15d457541179dce3b2474e82fb010504262b789b4820f1c24567403389a23524019408586c20212036c06d0aea2b0207bc10502023baa070c0e501c21a7206dcd51159d02a60e38106810b034c0424035806a29ba051cfd91fbe14f47c7408187320d7c6f382a7031e42f202cc931020241a2020c0410202041475640419d5603f4816400787aa0f3c1f088b1168e010426b802b010228d4003402b820a19aa003c3d5168e010436280f71162016426b809109ba15941ed83e106c21b4c57c8b310baa042401580db000e28440518e8316b606945fc858c800f043c05f8a3b015216340038a8a81ef191c36940d18dce18ac2d786b706461c4435a8080800f352c07b80068147034405140ab81e2045c0558ae4822f005c34e40f181e203bc00b8b8b19fd04560778d1c8227044c05580f1154d044e55480ef1809043e078892e821b0ffc0af41058812057a081c49f02bd0406205815e81ff105c0af40fd8842057a07bc41102bd03c6308815e81df18740af40eb882a057a074c3ef02bd0396311815e81c318540af40df8a76160206ec53b089d036e29d918481b314ec0bb404f8aaa013a06bc55b009d0356262804e81a7158402740d18aba013a067c4bf009d0336386804e816f030c05b40cb86ba087a011c3ff004502be0098a62805706c4015402381aa008a003c0af000e3d741348f60800f001c13640c58f722e0205cd0a9214614f480940b585ae170404040b383fe0c9400a80b19d0a08e47ce409f810e027a057d0451e9a09ac82540ab8c06057a053cbc9233202ca04fc09f04050296490804e8147154c027405d8f1601744348c6305ce080a050c78d049608fc1298e84813b03740af409b8e321a92017c02f0be102660178380812b00bc1234093805e315a048c02f17d1023601788ba811700bc3b04087805e0762042c02f0e3d020601786cc80f302ac25e406f8abe013a022c013008901ae30290de80b30f3c1f082ce80af0eec0af404f939a1cbc4e1404d860a1afc43a401d803a4552022c20f001100e64d28f8712a100be56d802e806b1ec453a402f8d9e0cba00bcdf1002e00bc12d80d301c2357c4798a1d091e225c01c8686805f005c3268607005e00d406485dc806b005c3268aba805f005c008802f0a62193430385830bb900be0178011002e193429585870d420e34668402f808a005a010c01316b5005e6f883ed056e0904326805905e2096c06980e100d6088c00b8339096a0d7443a88b103f6041410f86bd0d7e00bc592811f1546021c046855b088e024c530833916be00ec5ad890306fa004c0578009173a362a00bc05901a6096c6f88017009e063402b40179be2193402c80e104460fb412080d300d60bc4368801715561c1c5ad8013004204ac02b83d1141600d48b9866300021af41818125012603dc1f48098806b193436883871176024c037402186c22d8c568401796b6004c02c8021010e0bc46f880e1048200d404d8a0b18620fb400b864d01a601ac15b80791126024c2a48a61070e013203ccdf101c219345bf4021806a0fb412080591be2038404d801709260bc45058c310c9a088c069806b05461b4437d8297004a00840e3868702b20c9c5ad80bb04b6024409b86f90376377449f40358c9a37c402c825b01c2088c17880d3002214341f682b70da2030c064888b143a196401a823b0bbe1aec1d8842522e6) (q (ReplayFast.packedGroup 6 0x2d6a01fc9a10e5e265a01bc037159d00ee00480ba806f002c4174009959e0ce400440359626058c5a6403180ca1bf405082451f4100b638d871d001d006e5678337002205ec003812b0056002c37f850d064e0e1c1c6821d0116006c0168031095216a401b803b048a3f5c7e08137008e0d043ed8f8f0f5a036464184d1019e00d47ef403b959e12a40bd8007025600442868fa51f3e04dc02383410fb63e043d680d91906134406780351f5900de56784a902f6001c09580110a1a3a347448137008e0d043ed8e810f5a036464184d1019e3a4c01ac053134500ae1928027807e02c200fcacf066e0e4c599878c80332b3c003833900722b3c19c8007122d003e5678339001637c40038099011a2aac7ca8867071e003c5ad8019129204dc00e801f0c860204650401f959e005c65081ff002a0db482c401d959e03940778643002e367a00ccacf001602346f88339000e04ac7ca801916b5003e09b8acf001e37c44588339000e04ac5ad878d003a007c37e824b047e3a1200fce5103fe282c0ea8a251b1900763c68fc71d163f0c7df824506823e847c28a0b25d205c200cc78d064607fc00a8dd2801f2b3c19c8007064e37c44a4813716b6379c1618ca10dbe0db44f4820905fe1f843ea80af00bd0036567800706720c9c6f8800d2362001c4838acf064e35643ed87ad0fa61f7c15e8339000e04ac008850d0d46134425589fb14661e3410482ff06da295a006ca27142a288c5158bbd1451002e56780070e1e1c4438980cd0196002c12d8775001a04ac007870308a2124409b81571941003e567800d08821ae48b987130e22032c003812b0022002c3608df1084a10f42eb8473001e1ce400c8387168246fc4fa828a8033033438a870b00ee0e6400e80dc801f0e248a2829e801b2b3c389871101961c54003800d087a296c89381a0801b2b3c005825b019a1dd401b870280172b3c38a870f1be2002c07c807d1d420b2a003cacf002214bc00c8b4700162b3c008852f000e0d7c40a824100c5001e567800700320044297801f066e00345ad8acf0a5e2b3c5a380d103fe00540b380ef20d2040475e4007959e003c1af80110a5e006400f8b470dfe0cdc26c84d70016090440a8091021601740918acf0022007c19b80db001e0d7c2978019168e002c40a84d902161bfc02e833f04821a0426b80911f2a1374003839304fa01045ad804d064a0124143802703060d4401a400f959e00442978019003e2d1c37f84d7001a003c060800b005600ec1518aed002e0054055805880772b3c008852f001a006426b801f0dfe003c0608b47066e088c005802b019216340ce400f801e2b3c008852f001a006400f84d91556061c1aa803b05460e1c5ad8045002a01640788066808b0f3c1f085a880772b3c008852f001a006400f84d91556061c19b8223159e00442978019168e053a007cacf003e0cdc008852f00322d1c37f84d7001a22c40058091001e053c015ca0b010e0812007cacf003e0044297800f05460e4c1c68b5b0056005c031402b959e0064008852f003e2d1c02083370dfe0034005809309ae024400384d9015a13740ff8c6310d200540598049016a01640c180950139003e56780110a5e001c00c84d709ba007c19b86ff001a0f6c0ff800f168e136400580910056072c0208b5b002a1634059804905460e340c180590c9e0272015cacf003e0cdc00886ff0032135c2978b4701b6002c048800709ba00341ed81ff001e114c479802b072601045ad8249016623ac024402b959e007c19b80110dfe006426b852f168e002c048858d1cc624ba007cb471c9e002c073800f16b5007e5678011003214bc0108b47159e004429780f7003d009e5c289bd13ca03a487a4019959e37c400380110a5e003406d80271b52365c03d807d01f23a8413280a50036006405e80bf1c8e323c10e804509ce1b0c36389eb0bb60b6c01d826706be0cfc40a80df125e0514026804b0055013608780e10229012e05c80a3044e39047b24045959e0044297802700f601f400380bd1b2e029400c8c8f04ca3a8407c8da9001a1c6404d85df0d4200ee49780150c4200ac07280ef14d500ae831810d20d1009e56780110a5e1532003cacf002214bc2b283610bd6001c013802b021a03fc780402b9df204048744027959e0044297856506c217ac003802701fa04147794027959e004429780ea801f02442c64007959e15941b0800710ce004429785eb001700ac21f4007959e37c400380d1159e00442978027001a159426b8711001e1bfc04f800b06c217ac6f8808b0245009e5678007001637c4388856506c2004426e8a411a82193c1ad802719e6069434f867f0151001e5678011001e1bfc26b87111be20244005803b000e011400b85d50ef224ba022cacf0076001c008800f0dfe135c3888df10122002c2b283610a5e003404f8779125e193c022400b959e003c00884dd0aca0d84297800d0726002a022cacf002214bc4348c63001e1bfc6f8871109ae15941b0800d012a0d6c04980b480772b3c008800f0dfe135c3888df1012214bc2b283610bd600341c3838900b62d6c2c685d500b9001e5678011001e1bfc26b87111be2024406d852f0aca0d842f5808909ba001c04880db0075001e56780db0aca17ac0448711002e0a9432385d30d02001c03f807117fa) (ReplayFast.packedGroup 5 0x14010889100dd00165678001003a00440078655158600540048007004a00dc321812b16b60cdc193803b0a1a0014111802b03c20e7c09c8be51936043c482401d959e005401b8001064e00ec008850d003a00f415e8b0f0272015c64a403d959e00240038025006e00043218b5b066e012c01d401d959e00ec0048007004a00dc0008643001e00440058337064e14344e4806f104225ca00ac025006e244a007cacf004a00dc00a8017001e013c4898acf16b600dc0008337064e00ec008850d161e0e7c15e81e51635003e5678037002a005c00389ad159e00442868009000e009401b8001002a005c321803b064e007417287db0f5a222409c8acf006e005c4ce80250ca6003a00ecacf0762005400b8b5b006e00ec00381e103ca331c5a58139167d00560048015003a03ac013c00903fe001c012812b00a23eba00ecacf001200040ff8007004a04ac19b8011064e00ec017803d1b7e371c00e8faf1292367c0888de6803b2b3c0008009000e00940958b5b066e007410e8026807b0024003802502562d6c7d3801d20c500be567802500020cdc193803b00221434004809700822d3c4fa4025959e0094005882f006e23ec5678025001620bc2894025800e1ca45678053002e00fc008800b0a1a00943ec87db0f1e1eb401e802f01a639241de8166807b2b3c5ad803b00221434004801502ce00f41de8ab2804b2b3c0298017007e2d6c000800b066e0c9c01d800900aa00540b39199026e00940718645010a0114302893f0f2625ba02ac24100a700dc2dd400f80de003a020c03b0012001c03c400f959e0044000800b001d00de39a84ae801f219c31a800e804300241fb81ee800b2b3c00083370c0d00065678df1023600dc003800900020ebc5ad803b129200140be400180022d6a002c11b044500065678005008e12ac010811b006e00ec008850d09a220dc3dc8df1044600040928bff043100165678021000a2b3c0208007059232ac56680530012008401b812b00762d140f28fa303fe005c5e240538012001c01b805080832b3c01b803b0082096c0b08acf0082096c4d78acf0082096c5ad8009004200dc003812b0076005c00281ff028e3e8a028c9170071004e567892f002600ec5dd806903d237c4603404f800e32d2026cacf007600442868009000e28e45358a4f14aa0afc12d80570c860ed2025cbe5007a301a024cc17184e00f4558403780921cb401b8861009300dc2114045959e00ec008850d03250106567800711e900de567800711ea2b3c6b7825b006e00fc07a8045008e01044814047800e1ca2022cacf002e059a020cacf002214342d283590c0a))) (q (ReplayFast.packedGroup 4 0x2c0278e63002e005419b8025005a0024003812b16b600741cc8029003e01041d68fa5089a00d2005cacf002a0004012800b0952001c19380110a1a0024006803900650056000802500161b2c406801900390036012803b002a0034000832700762ef409b400d959e00040128005005a002c36584a904b600dc193803b0022143400d84d1106e1ee400e9263069630ac00b800c803b00040048007004a04ac5ad825300621bf40508e8a80372b3c002825b004a058401d400d959e001412d802500020044193803b0a1a003400d84d11cc620dc062804880172b3c008800100160cdc37f808a80372b3c002825b135d004e5678001066e0094016800716b600dc008800b0dfe0c9c00483871666022c11184a90d962c341a58047003a190c289801b0026013200ecacf000e00940008337064e00ec008850d00120acc01580a70fb61eb400e84d080572d6c01d81e903ca24f2010c02500020c9c01d8009000e32840478068801f2b3c0038001001200940958b5b001e0084027801705660064059402180a62b3c0038009004a04ac5ad803b002e0acc059801d8072005639790fa801f001c0008009004a04ac5ad80190f19001600780050482013a002c00f04822b3c007835f004a00dc008800100160c9c01d850d0012001c321801d0216) (q (ReplayFast.packedGroup 3 0xdf2002cacf0006005c120802e8007000c006801480072b3c00a800f00a60acc00b800100160cdc06383d1070e001421e825b0012001c012812b16b600ec009801b028e000c7d28f9d1f52009c14e85e707420dca00acacf001e014c15980170002002c19b80c707a210f40048007004a04ac01d80390d5e000c7ce8fa9004e179c0114013959e003c02982b3002e1cbc010400f80261cbc0074013801610f40048007004a04ac01c85130006398c22d8996801f2b3c005843d0012001c012812b006e32842118003002e398c120808f03fe3ea463b8042801b1cbc00389b080170ec40128001001e004c00c8acf0002) (ReplayFast.packedGroup 0 0x5678011000e143401d8001064e000c029800500120e7c3944009804a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40718 : (runProg 6 (evenMask 217) (s40718,get4 s40718 0) p40718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h15 h40 h64 h76 h84 h85 h87 h96 h99 h104 h112 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40718 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7276 u99 99) u116 116),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z4915 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5492 u112 112),Z1820,Z1820⟩,⟨Z2668,(R Z6404 u85 85),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7586 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5061 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z5716 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6732,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4736 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,(R Z5190 u84 84),Z1364,Z1364⟩,⟨Z2234,(R Z5839 u112 112),Z2234,Z2234⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6867 u99 99) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4822 u12 12) u76 76),Z657,Z657⟩,⟨(R u96 Z1633 96),(R Z5309 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2427 u15 15),Z6104,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3425,Z7054,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3679,(R Z7409 u116 116),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z4951 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1837 40),(R Z5544 u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2684,(R Z6484 u85 85),Z2684,Z2684⟩⟩,⟨⟨Z292,(R (R (R Z3978 u12 12) u76 76) u84 84),Z7620,Z292⟩,⟨(R u7 Z1149 7),(R Z5088 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2052 40),(R Z5749 u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6764,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z484,(R (R (R Z4759 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨Z1391,Z5224,Z1391,Z1391⟩,⟨Z2259,(R Z5856 u127 127),Z2259,Z2259⟩,⟨(R u64 Z3219 64),(R Z6894 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z702,(R (R (R Z4858 u12 12) u76 76) u127 127),Z702,Z702⟩,⟨(R u1 Z1663 1),Z5369,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z6188 u85 85),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3471,Z7084,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R Z7499 u116 116),(R u1 Z41 1)⟩,⟨Z984,(R Z5001 u127 127),Z984,Z984⟩,⟨Z1898,(R Z5580 u127 127),Z1898,Z1898⟩,⟨(R Z2770 u85 85),Z6572,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4160 u84 84),Z7727,(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5132 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z5787 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),Z6807,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z531,(R (R Z4780 u12 12) u76 76),Z531,Z531⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z5964,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,Z6933,Z3322,Z3322⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z4875 u12 12) u76 76) u127 127),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1735,Z5406,Z1735,Z1735⟩,⟨Z2556,Z6260,Z2556,Z2556⟩,⟨Z3527,(R (R Z7116 u85 85) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,Z7543,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5037 u112 112),Z1046,Z1046⟩,⟨Z1956,(R Z5690 u112 112),Z1956,Z1956⟩,⟨Z2830,Z6672,Z2830,Z2830⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4624 u112 112),Z7767,(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1312 u58 58),(R (R Z5171 u84 84) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2183,(R Z5816 u127 127),Z2183,Z2183⟩,⟨(R u57 Z3032 57),(R Z6837 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4801 u12 12) u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5288,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2384 126),Z6030,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z6985 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z864,(R (R (R Z4893 u12 12) u76 76) u127 127),Z864,Z864⟩,⟨Z1758,(R Z5453 u127 127),Z1758,Z1758⟩,⟨Z2613,Z6340,Z2613,Z2613⟩,⟨Z3574,Z7202,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7299,(R u1 Z12 1)⟩,⟨Z917,Z4926,Z917,Z917⟩,⟨(R u40 Z1824 40),(R Z5498 u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2672,Z6416,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,Z7591,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u85 85),(R (R Z5066 u84 84) u112 112),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u7 Z1997 7),(R Z5732 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z6736 u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4742 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5194,Z1373,Z1373⟩,⟨(R Z2240 u99 99),(R Z5843 u112 112),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6881 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1638 96),Z5313,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2449 u112 112),Z6120,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3441,Z7060,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R Z7442 u116 116),(R u65 Z29 65)⟩,⟨Z972,Z4957,Z972,Z972⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5555,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2689,Z6500,Z2689,Z2689⟩⟩,⟨⟨Z296,(R (R (R Z4023 u12 12) u76 76) u112 112),(R Z7630 u116 116),Z296⟩,⟨(R Z1203 u32 32),(R Z5097 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z6780,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1396,Z5229,Z1396,Z1396⟩,⟨Z2270,(R Z5861 u127 127),Z2270,Z2270⟩,⟨(R Z3237 u61 61),(R Z6899 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4863 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5376,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6204,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,(R Z7088 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7512,(R u1 Z45 1)⟩,⟨Z988,Z5008,Z988,Z988⟩,⟨Z1919,(R Z5656 u112 112),Z1919,Z1919⟩,⟨(R u126 Z2806 126),Z6592,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,Z7740,(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R Z5137 u84 84) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z5791,Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R Z6811 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4784 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1485,Z5271,Z1485,Z1485⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨Z3328,Z6942,Z3328,Z3328⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z4879 u12 12) u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1741,(R Z5417 u127 127),Z1741,Z1741⟩,⟨(R (R Z2581 u54 54) u58 58),Z6284,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3546,Z7128,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z160,Z3789,(R (R Z7550 u99 99) u116 116),Z160⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨Z1968,Z5695,Z1968,Z1968⟩,⟨Z2837,Z6708,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),Z4640,(R (R Z7801 u99 99) u116 116),(R u71 Z365 71)⟩,⟨Z1322,(R (R Z5176 u84 84) u112 112),Z1322,Z1322⟩,⟨Z2188,(R Z5820 u112 112),Z2188,Z2188⟩,⟨(R u121 Z3047 121),Z6845,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,(R (R Z4805 u12 12) u76 76),Z632,Z632⟩,⟨Z1553,(R Z5292 u112 112),Z1553,Z1553⟩,⟨(R Z2396 u112 112),Z6044,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3384,Z6993,Z3384,Z3384⟩⟩,⟨⟨Z879,(R (R Z4898 u12 12) u76 76),Z879,Z879⟩,⟨Z1762,(R Z5463 u127 127),Z1762,Z1762⟩,⟨Z2632,(R Z6356 u85 85),Z2632,Z2632⟩,⟨Z3591,Z7211,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,Z7322,(R u1 Z16 1)⟩,⟨(R Z938 u3 3),Z4932,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1828,(R Z5508 u127 127),Z1828,Z1828⟩,⟨Z2676,(R Z6444 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z262,Z3854,Z7596,Z262⟩,⟨(R u7 Z1135 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5736 u112 112),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u40 Z2888 40),Z6744,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z459,(R (R Z4746 u12 12) u76 76),Z459,Z459⟩,⟨Z1379,(R Z5207 u127 127),Z1379,Z1379⟩,⟨Z2244,(R Z5847 u112 112),Z2244,Z2244⟩,⟨(R u126 Z3197 126),Z6886,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,(R (R Z4847 u12 12) u76 76),Z683,Z683⟩,⟨(R u96 Z1646 96),(R Z5333 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2453 u127 127),(R Z6144 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3447,Z7068,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R Z7486 u116 116),(R u65 Z33 65)⟩,⟨Z976,Z4968,Z976,Z976⟩,⟨Z1877,Z5560,Z1877,Z1877⟩,⟨Z2735,(R Z6528 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7639 u85 85),(R u7 Z305 7)⟩,⟨(R u96 Z1222 96),(R Z5106 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),(R Z5769 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2950 121),(R Z6794 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4768 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5254,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5866,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6918,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5390 u112 112),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z6228 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,Z7096,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,Z7522,(R u65 Z65 65)⟩,⟨Z994,(R Z5020 u127 127),Z994,Z994⟩,⟨Z1923,(R Z5671 u127 127),Z1923,Z1923⟩,⟨(R u126 Z2813 126),Z6620,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4392,Z7747,(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5796 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6817,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4792 u12 12) u76 76) u112 112),Z599,Z599⟩,⟨(R Z1498 u85 85),(R Z5278 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3352,Z6956,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5422,Z1749,Z1749⟩,⟨(R (R Z2586 u54 54) u58 58),Z6300,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3551,(R Z7135 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z3805,(R Z7562 u116 116),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5048,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1975,Z5699,Z1975,Z1975⟩,⟨Z2846,Z6716,Z2846,Z2846⟩⟩,⟨⟨Z387,(R Z4666 u112 112),(R (R Z7830 u99 99) u116 116),Z387⟩,⟨Z1339,(R Z5181 u84 84),Z1339,Z1339⟩,⟨Z2198,Z5828,Z2198,Z2198⟩,⟨(R u121 Z3060 121),(R Z6854 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z646,(R (R Z4809 u12 12) u76 76),Z646,Z646⟩,⟨Z1571,(R (R Z5297 u112 112) u127 127),Z1571,Z1571⟩,⟨Z2406,Z6060,Z2406,Z2406⟩,⟨Z3390,Z7000,Z3390,Z3390⟩⟩,⟨⟨Z897,(R (R (R Z4902 u12 12) u76 76) u127 127),Z897,Z897⟩,⟨Z1779,(R Z5474 u112 112),Z1779,Z1779⟩,⟨Z2657,Z6368,Z2657,Z2657⟩,⟨Z3608,(R Z7225 u116 116),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7398,(R u65 Z21 65)⟩,⟨(R Z943 u3 3),Z4944,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1833,Z5534,Z1833,Z1833⟩,⟨Z2680,(R Z6460 u85 85),Z2680,Z2680⟩⟩,⟨⟨Z270,Z3868,Z7608,Z270⟩,⟨(R u7 Z1143 7),(R Z5082 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2042 40),(R Z5742 u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6751,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R (R Z4751 u12 12) u76 76) u84 84),Z472,Z472⟩,⟨Z1386,Z5216,Z1386,Z1386⟩,⟨Z2250,(R (R Z5851 u112 112) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3207 126),Z6890,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z692,(R (R Z4853 u12 12) u76 76),Z692,Z692⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5362 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6172,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3456,(R Z7075 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7493,(R u1 Z37 1)⟩,⟨Z980,Z4976,Z980,Z980⟩,⟨Z1893,(R Z5565 u127 127),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6548,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4108,(R Z7666 u85 85),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5111 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2115 121),(R (R Z5773 u112 112) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z6802,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z4776 u12 12) u76 76),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u96 Z1433 96),Z5260,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5871 u127 127),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4871 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5398 u112 112),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7103,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R Z7537 u116 116),(R u65 Z69 65)⟩,⟨Z1032,Z5031,Z1032,Z1032⟩,⟨Z1931,(R Z5679 u127 127),Z1931,Z1931⟩,⟨Z2825,(R (R Z6648 u99 99) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4524,Z7756,(R u7 Z340 7)⟩,⟨Z1288,(R (R Z5164 u84 84) u127 127),Z1288,Z1288⟩,⟨Z2173,(R (R Z5801 u112 112) u127 127),Z2173,Z2173⟩,⟨(R u57 Z3022 57),Z6829,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,(R (R Z4796 u12 12) u76 76),Z618,Z618⟩,⟨(R u126 Z1535 126),Z5283,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6016,Z2346,Z2346⟩,⟨Z3359,Z6968,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5427,Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z6316,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3568,(R Z7161 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3818,Z7578,(R Z190 u84 84)⟩,⟨Z1114,(R Z5056 u127 127),Z1114,Z1114⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5705,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2851,Z6720,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z402 1),(R Z4707 u127 127),(R Z7851 u116 116),(R u1 Z402 1)⟩,⟨Z1347,(R Z5185 u84 84),Z1347,Z1347⟩,⟨Z2210,(R Z5834 u127 127),Z2210,Z2210⟩,⟨(R u64 Z3089 64),(R Z6861 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z651,(R (R Z4816 u12 12) u76 76),Z651,Z651⟩,⟨(R Z1579 u15 15),Z5304,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2422,(R Z6076 u99 99),Z2422,Z2422⟩,⟨Z3417,Z7015,Z3417,Z3417⟩⟩,⟨⟨Z909,(R Z4909 u84 84),Z909,Z909⟩,⟨(R Z1790 u3 3),(R Z5487 u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6390,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3613,(R Z7255 u116 116),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7293,(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R (R Z4920 u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1821,(R (R Z5493 u112 112) u127 127),Z1821,Z1821⟩,⟨Z2669,Z6408,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,Z7588,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u85 85),(R Z5063 u84 84),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u7 Z1993 7),(R Z5718 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6733,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4737 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,(R (R Z5191 u84 84) u127 127),Z1368,Z1368⟩,⟨(R Z2236 u99 99),(R Z5840 u112 112),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6868 u99 99),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4823 u12 12) u76 76),Z663,Z663⟩,⟨(R u96 Z1634 96),Z5310,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2438,Z6108,Z2438,Z2438⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z7412,(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4952,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1838,Z5551,Z1838,Z1838⟩,⟨Z2685,(R (R Z6488 u85 85) u116 116),Z2685,Z2685⟩⟩,⟨⟨Z293,(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7621 u116 116),Z293⟩,⟨Z1182,(R Z5094 u84 84),Z1182,Z1182⟩,⟨(R u40 Z2053 40),(R Z5751 u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2940 57),(R Z6772 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z485,(R (R (R Z4760 u12 12) u76 76) u84 84),Z485,Z485⟩,⟨Z1392,Z5225,Z1392,Z1392⟩,⟨(R Z2264 u12 12),Z5858,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 Z3220 64),Z6895,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z703,(R (R Z4859 u12 12) u76 76),Z703,Z703⟩,⟨(R u1 Z1666 1),Z5371,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6192,Z2507,Z2507⟩,⟨Z3472,Z7085,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7500,(R u1 Z42 1)⟩,⟨Z985,(R Z5005 u112 112),Z985,Z985⟩,⟨Z1899,Z5581,Z1899,Z1899⟩,⟨(R Z2771 u85 85),(R Z6576 u99 99),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4171 u84 84),(R Z7734 u99 99),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5133 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z5788 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),Z6808,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z532,(R (R Z4781 u12 12) u76 76),Z532,Z532⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5267 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5968,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z6936,Z3323,Z3323⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R Z4876 u12 12) u76 76) u112 112),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1738,(R Z5407 u127 127),Z1738,Z1738⟩,⟨Z2560,Z6264,Z2560,Z2560⟩,⟨Z3530,Z7119,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R Z7544 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5038 u112 112),Z1047,Z1047⟩,⟨Z1957,(R Z5691 u112 112),Z1957,Z1957⟩,⟨Z2831,Z6692,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z361 71),Z4630,(R Z7768 u116 116),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5172 u84 84) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2185,(R Z5817 u112 112),Z2185,Z2185⟩,⟨(R u57 Z3033 57),Z6839,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z626,(R (R Z4802 u12 12) u76 76),Z626,Z626⟩,⟨(R u126 Z1544 126),Z5289,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),Z6032,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z6988,Z3378,Z3378⟩⟩,⟨⟨Z873,(R (R Z4894 u12 12) u76 76),Z873,Z873⟩,⟨Z1759,(R Z5457 u112 112),Z1759,Z1759⟩,⟨Z2619,(R Z6344 u116 116),Z2619,Z2619⟩,⟨Z3575,Z7204,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R Z7300 u99 99),(R u1 Z13 1)⟩,⟨Z919,Z4929,Z919,Z919⟩,⟨(R u40 Z1825 40),Z5500,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2673,(R Z6424 u99 99),Z2673,Z2673⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,Z7593,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u85 85),(R Z5068 u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2018 71),(R Z5733 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2884 40),Z6737,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4743 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨(R Z2241 u99 99),(R Z5844 u112 112),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6883 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z679,(R (R Z4840 u12 12) u76 76),Z679,Z679⟩,⟨(R u96 Z1640 96),Z5316,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6124 u85 85),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3443,(R Z7061 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R Z7451 u116 116),(R u65 Z30 65)⟩,⟨Z973,(R Z4959 u112 112),Z973,Z973⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5556,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2690,(R Z6508 u99 99),Z2690,Z2690⟩⟩,⟨⟨Z297,(R (R (R Z4024 u12 12) u76 76) u112 112),Z7631,Z297⟩,⟨Z1205,(R Z5098 u84 84),Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R Z5760 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z6786 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1398,Z5231,Z1398,Z1398⟩,⟨Z2271,(R Z5862 u127 127),Z2271,Z2271⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6900,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4864 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5377,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6208 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7091,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R Z7515 u99 99),(R u65 Z62 65)⟩,⟨Z989,(R Z5011 u127 127),Z989,Z989⟩,⟨Z1920,Z5658,Z1920,Z1920⟩,⟨(R u126 Z2807 126),(R Z6596 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4244,Z7742,(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1271 121),(R (R Z5147 u84 84) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z5792,Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z6814,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4785 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1495 u85 85),Z5274,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2332,(R Z5984 u85 85),Z2332,Z2332⟩,⟨Z3331,Z6946,Z3331,Z3331⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4880 u12 12) u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1743,Z5419,Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6288 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3547,Z7129,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3793,Z7553,(R (R Z162 u3 3) u12 12)⟩,⟨Z1079,Z5044,Z1079,Z1079⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨Z2839,(R Z6712 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z366 71),Z4644,(R Z7813 u116 116),(R u71 Z366 71)⟩,⟨Z1328,(R (R (R Z5177 u84 84) u112 112) u127 127),Z1328,Z1328⟩,⟨Z2189,(R Z5821 u112 112),Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R Z6846 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,(R (R (R Z4806 u12 12) u76 76) u112 112),Z635,Z635⟩,⟨Z1564,(R Z5293 u112 112),Z1564,Z1564⟩,⟨Z2401,Z6048,Z2401,Z2401⟩,⟨Z3385,Z6995,Z3385,Z3385⟩⟩,⟨⟨Z882,(R (R Z4899 u12 12) u76 76),Z882,Z882⟩,⟨Z1763,(R Z5466 u112 112),Z1763,Z1763⟩,⟨Z2634,Z6360,Z2634,Z2634⟩,⟨Z3593,Z7216,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R Z7330 u116 116),(R u1 Z17 1)⟩,⟨(R Z940 u3 3),(R Z4936 u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u40 Z1829 40),Z5524,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2677,Z6448,Z2677,Z2677⟩⟩,⟨⟨Z267,Z3861,Z7602,Z267⟩,⟨(R u7 Z1137 7),(R Z5073 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2035 40),(R (R Z5737 u112 112) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6745,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4748 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨Z2245,(R Z5848 u112 112),Z2245,Z2245⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z685,(R (R (R Z4848 u12 12) u76 76) u127 127),Z685,Z685⟩,⟨(R u96 Z1649 96),Z5353,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u40 Z2459 40),Z6148,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3449,Z7069,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,Z7490,(R u65 Z34 65)⟩,⟨Z977,Z4970,Z977,Z977⟩,⟨Z1879,Z5561,Z1879,Z1879⟩,⟨Z2738,Z6532,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),Z4056,(R Z7643 u85 85),(R u7 Z309 7)⟩,⟨(R u96 Z1223 96),(R Z5107 u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2100 57),(R Z5770 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2951 121),Z6795,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R (R Z4769 u12 12) u76 76),Z493,Z493⟩,⟨(R u96 Z1421 96),Z5255,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5868 u127 127),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6919,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4868 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,Z5392,Z1715,Z1715⟩,⟨(R u121 Z2541 121),Z6232,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,Z7097,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7528,(R u65 Z66 65)⟩,⟨Z1025,(R Z5022 u112 112),Z1025,Z1025⟩,⟨Z1924,Z5672,Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6628,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4396 u112 112),(R Z7751 u99 99),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5156 u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5797 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6818 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z605,(R (R Z4793 u12 12) u76 76),Z605,Z605⟩,⟨(R Z1499 u85 85),Z5279,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨Z3353,(R Z6957 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z5423,Z1750,Z1750⟩,⟨Z2592,(R Z6304 u85 85),Z2592,Z2592⟩,⟨Z3563,Z7136,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3806,(R Z7564 u116 116),(R (R Z166 u3 3) u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5050 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z5700,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2848,Z6717,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R Z4668 u112 112),(R Z7831 u99 99),(R u1 Z389 1)⟩,⟨Z1340,(R (R Z5182 u84 84) u127 127),Z1340,Z1340⟩,⟨Z2200,Z5829,Z2200,Z2200⟩,⟨(R Z3069 u127 127),(R Z6856 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z647,(R (R Z4810 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1574 u15 15) u32 32),Z5301,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2407,Z6064,Z2407,Z2407⟩,⟨Z3412,(R Z7007 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z899,(R (R (R Z4903 u12 12) u76 76) u127 127),Z899,Z899⟩,⟨(R Z1787 u3 3),(R Z5480 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6372,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3609,(R Z7241 u99 99),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,Z7400,(R u65 Z22 65)⟩,⟨Z958,(R Z4945 u112 112),Z958,Z958⟩,⟨Z1834,(R Z5535 u112 112),Z1834,Z1834⟩,⟨Z2681,(R Z6464 u85 85),Z2681,Z2681⟩⟩,⟨⟨Z271,Z3875,(R Z7614 u99 99),Z271⟩,⟨(R u7 Z1145 7),(R Z5083 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2044 40),Z5744,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6753,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R (R Z4752 u12 12) u76 76) u84 84),Z473,Z473⟩,⟨Z1388,Z5219,Z1388,Z1388⟩,⟨Z2253,(R (R Z5852 u112 112) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3208 126),Z6891,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z693,(R (R Z4854 u12 12) u76 76),Z693,Z693⟩,⟨(R (R u96 Z1657 96) u128 128),Z5363,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u40 Z2463 40),Z6176,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3458,Z7078,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7494 u99 99),(R u1 Z38 1)⟩,⟨Z981,(R Z4995 u112 112),Z981,Z981⟩,⟨Z1894,(R (R Z5571 u112 112) u127 127),Z1894,Z1894⟩,⟨Z2748,Z6560,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z319 71),(R Z4122 u84 84),(R Z7695 u116 116),(R u71 Z319 71)⟩,⟨Z1235,(R Z5112 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5778 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6803,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R Z4777 u12 12) u76 76) u112 112),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5261 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2295,(R Z5872 u127 127),Z2295,Z2295⟩,⟨Z3319,(R Z6925 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z754,(R (R Z4872 u12 12) u76 76),Z754,Z754⟩,⟨Z1726,(R Z5399 u112 112),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6248 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z7104,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R Z7539 u99 99),(R u65 Z70 65)⟩,⟨Z1038,Z5032,Z1038,Z1038⟩,⟨(R u40 Z1937 40),(R Z5680 u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2826,(R Z6652 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4586 u127 127),(R Z7757 u116 116),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1302,(R (R Z5165 u84 84) u112 112),Z1302,Z1302⟩,⟨Z2175,(R Z5806 u127 127),Z2175,Z2175⟩,⟨(R u57 Z3029 57),Z6830,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4797 u12 12) u76 76),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1536 126),(R Z5284 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨Z3372,(R Z6969 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4889 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5428,Z1755,Z1755⟩,⟨(R Z2610 u116 116),Z6320,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3569,Z7167,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3821,Z7579,(R (R Z191 u76 76) u84 84)⟩,⟨Z1115,(R Z5057 u84 84),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5706 u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2852,Z6722,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),(R Z4730 u127 127),(R Z7852 u116 116),(R u65 Z415 65)⟩,⟨Z1349,(R (R Z5186 u84 84) u127 127),Z1349,Z1349⟩,⟨Z2221,(R Z5836 u127 127),Z2221,Z2221⟩,⟨Z3091,(R Z6863 u99 99),Z3091,Z3091⟩⟩,⟨⟨Z652,(R (R Z4818 u12 12) u76 76),Z652,Z652⟩,⟨(R u96 Z1580 96),(R Z5306 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2423 u15 15),Z6080,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3420,(R (R Z7020 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z910,(R Z4912 u84 84),Z910,Z910⟩,⟨(R Z1791 u3 3),(R Z5488 u112 112),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6392,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3620,Z7256,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7294,(R u1 Z6 1)⟩,⟨Z915,Z4921,Z915,Z915⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2670,Z6410,Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,Z7589,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u85 85),(R Z5064 u84 84),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u7 Z1995 7),(R Z5724 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6734,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4739 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5192 u84 84) u127 127),Z1369,Z1369⟩,⟨(R Z2237 u99 99),(R Z5841 u112 112),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3120 u128 128),Z6878,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4825 u12 12) u76 76) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1635 96),(R Z5311 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2440,Z6112,Z2440,Z2440⟩,⟨Z3428,Z7057,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,Z7413,(R u65 Z27 65)⟩,⟨(R Z969 u87 87),Z4955,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1859,(R Z5552 u112 112),Z1859,Z1859⟩,⟨Z2686,(R Z6492 u85 85),Z2686,Z2686⟩⟩,⟨⟨Z294,(R (R Z4004 u12 12) u76 76),Z7627,Z294⟩,⟨Z1183,(R (R Z5095 u84 84) u112 112),Z1183,Z1183⟩,⟨(R u40 Z2054 40),(R Z5752 u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2941 57),(R Z6777 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),Z486,Z486⟩,⟨Z1393,Z5227,Z1393,Z1393⟩,⟨(R Z2267 u12 12),(R Z5859 u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3221 64),Z6897,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z704,(R (R (R Z4861 u12 12) u76 76) u112 112),Z704,Z704⟩,⟨(R u1 Z1672 1),(R Z5372 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6196,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7086,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R (R Z7505 u85 85) u99 99),(R u1 Z43 1)⟩,⟨Z986,Z5006,Z986,Z986⟩,⟨Z1905,(R Z5583 u127 127),Z1905,Z1905⟩,⟨(R u126 Z2800 126),Z6580,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4200,Z7738,(R u71 Z327 71)⟩,⟨(R u121 Z1265 121),(R Z5135 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z5789 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6809,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z538,(R (R Z4782 u12 12) u76 76),Z538,Z538⟩,⟨(R (R Z1470 u30 30) u61 61),Z5268,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2323,Z5972,Z2323,Z2323⟩,⟨Z3324,Z6938,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R (R Z4877 u12 12) u76 76),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1739,Z5408,Z1739,Z1739⟩,⟨Z2563,(R Z6268 u99 99),Z2563,Z2563⟩,⟨Z3531,Z7124,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z7545,Z141⟩,⟨Z1049,(R Z5040 u112 112),Z1049,Z1049⟩,⟨Z1959,(R (R Z5692 u112 112) u127 127),Z1959,Z1959⟩,⟨Z2832,Z6700,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z362 71),Z4632,(R (R Z7780 u99 99) u116 116),(R u71 Z362 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5173 u84 84) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2186,(R Z5818 u112 112),Z2186,Z2186⟩,⟨(R u57 Z3034 57),Z6840,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,(R (R Z4803 u12 12) u76 76),Z629,Z629⟩,⟨(R u126 Z1545 126),Z5290,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2393 126),Z6036,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,(R Z6990 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z875,(R (R Z4895 u12 12) u76 76),Z875,Z875⟩,⟨Z1760,Z5461,Z1760,Z1760⟩,⟨Z2620,Z6348,Z2620,Z2620⟩,⟨Z3581,Z7205,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7303,(R u1 Z14 1)⟩,⟨Z922,(R Z4930 u112 112),Z922,Z922⟩,⟨Z1826,(R Z5502 u127 127),Z1826,Z1826⟩,⟨Z2674,Z6428,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,Z7594,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5069 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2019 71),(R Z5734 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z6739,Z2885,Z2885⟩⟩,⟨⟨Z436,(R (R (R Z4744 u12 12) u76 76) u112 112),Z436,Z436⟩,⟨Z1376,(R Z5201 u112 112),Z1376,Z1376⟩,⟨Z2242,(R Z5845 u112 112),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z680,(R (R (R Z4842 u12 12) u76 76) u112 112),Z680,Z680⟩,⟨(R u96 Z1643 96),(R Z5320 u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6128,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3445,Z7064,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R (R Z7472 u99 99) u116 116),(R u65 Z31 65)⟩,⟨Z974,Z4964,Z974,Z974⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5558 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2691,Z6512,Z2691,Z2691⟩⟩,⟨⟨Z298,(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7632 u116 116),Z298⟩,⟨(R Z1206 u32 32),(R (R Z5101 u84 84) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5761 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6791 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1403,(R Z5251 u112 112),Z1403,Z1403⟩,⟨Z2276,Z5863,Z2276,Z2276⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6904,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4865 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5381 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),Z6212,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3501,Z7092,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,Z7518,(R u65 Z63 65)⟩,⟨Z990,(R Z5014 u112 112),Z990,Z990⟩,⟨Z1921,(R Z5662 u127 127),Z1921,Z1921⟩,⟨(R u126 Z2809 126),Z6600,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,Z4248,Z7745,Z334⟩,⟨(R u121 Z1274 121),(R Z5148 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z5793,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z6815,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4787 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1496,(R Z5276 u127 127),Z1496,Z1496⟩,⟨Z2334,Z5988,Z2334,Z2334⟩,⟨Z3341,(R Z6952 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z811,(R (R (R Z4882 u12 12) u76 76) u127 127),Z811,Z811⟩,⟨Z1744,Z5420,Z1744,Z1744⟩,⟨(R Z2584 u58 58),Z6292,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3548,(R Z7130 u99 99),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3799,Z7554,(R (R Z163 u3 3) u12 12)⟩,⟨Z1082,(R Z5046 u127 127),Z1082,Z1082⟩,⟨(R Z1971 u104 104),(R Z5697 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2840,Z6713,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z368 71),(R Z4648 u127 127),(R Z7815 u116 116),(R u71 Z368 71)⟩,⟨Z1336,(R Z5178 u84 84),Z1336,Z1336⟩,⟨Z2194,(R (R Z5822 u112 112) u127 127),Z2194,Z2194⟩,⟨(R u121 Z3058 121),Z6847,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z638,(R (R Z4807 u12 12) u76 76),Z638,Z638⟩,⟨Z1566,(R Z5294 u112 112),Z1566,Z1566⟩,⟨Z2402,Z6052,Z2402,Z2402⟩,⟨Z3386,Z6998,Z3386,Z3386⟩⟩,⟨⟨Z888,(R (R (R Z4900 u12 12) u76 76) u127 127),Z888,Z888⟩,⟨Z1764,(R Z5472 u127 127),Z1764,Z1764⟩,⟨Z2635,Z6362,Z2635,Z2635⟩,⟨Z3595,Z7217,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3666,(R Z7360 u116 116),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z941 u3 3),Z4937,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u40 Z1830 40),Z5527,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2678,(R Z6452 u85 85),Z2678,Z2678⟩⟩,⟨⟨Z268,Z3864,(R Z7603 u116 116),Z268⟩,⟨(R u7 Z1139 7),(R Z5076 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2036 40),Z5740,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2897 40),(R Z6746 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4749 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,Z5213,Z1384,Z1384⟩,⟨Z2247,(R (R Z5849 u112 112) u127 127),Z2247,Z2247⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z689,(R (R Z4850 u12 12) u76 76),Z689,Z689⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5356 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6160,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3451,Z7072,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z7491,Z35⟩,⟨Z978,Z4971,Z978,Z978⟩,⟨Z1885,Z5562,Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6536,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4068,(R (R Z7650 u85 85) u116 116),(R u7 Z316 7)⟩,⟨Z1224,(R (R Z5108 u84 84) u112 112),Z1224,Z1224⟩,⟨(R u57 Z2102 57),(R Z5771 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2952 121),Z6796,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z509,(R (R Z4770 u12 12) u76 76),Z509,Z509⟩,⟨Z1424,Z5256,Z1424,Z1424⟩,⟨(R Z2292 u76 76),Z5869,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6920 u85 85),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,Z5393,Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z6236,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z7099,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7529 u116 116),(R u65 Z67 65)⟩,⟨Z1027,Z5026,Z1027,Z1027⟩,⟨(R u40 Z1925 40),(R Z5673 u112 112),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z2816 126),(R Z6632 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4402,(R (R Z7752 u99 99) u116 116),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1280 121),(R Z5157 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5799 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6822 u85 85) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z606,(R (R Z4794 u12 12) u76 76),Z606,Z606⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5280,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2344,(R Z6004 u99 99),Z2344,Z2344⟩,⟨Z3355,Z6958,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z5424 u112 112),Z1752,Z1752⟩,⟨Z2605,Z6308,Z2605,Z2605⟩,⟨Z3564,Z7142,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3808,(R Z7566 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5051,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,(R Z5701 u127 127),Z1977,Z1977⟩,⟨Z2849,Z6718,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4670 u112 112) u127 127),(R (R Z7832 u99 99) u116 116),(R u1 Z392 1)⟩,⟨Z1341,(R Z5183 u84 84),Z1341,Z1341⟩,⟨Z2206,(R Z5831 u127 127),Z2206,Z2206⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨Z649,(R (R (R Z4812 u12 12) u76 76) u127 127),Z649,Z649⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5302 u127 127),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2413,Z6068,Z2413,Z2413⟩,⟨Z3413,Z7013,Z3413,Z3413⟩⟩,⟨⟨Z907,(R Z4904 u84 84),Z907,Z907⟩,⟨(R Z1788 u3 3),(R Z5481 u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2661 u116 116),(R Z6376 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3610,Z7245,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,Z7407,(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4946,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 Z1835 40),(R Z5541 u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2682,(R (R Z6468 u85 85) u99 99),Z2682,Z2682⟩⟩,⟨⟨Z272,Z3881,(R Z7615 u99 99),Z272⟩,⟨(R u7 Z1146 7),(R Z5086 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2047 40),Z5745,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6757 u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z476,(R (R (R Z4754 u12 12) u76 76) u84 84),Z476,Z476⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨Z2254,Z5854,Z2254,Z2254⟩,⟨(R u126 Z3209 126),Z6892,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z699,(R (R Z4856 u12 12) u76 76),Z699,Z699⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5366 u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6180,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,⟨Z3469,Z7082,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,Z7497,(R u1 Z39 1)⟩,⟨Z982,Z4997,Z982,Z982⟩,⟨Z1895,Z5577,Z1895,Z1895⟩,⟨Z2757,(R Z6564 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z4123 u84 84),(R Z7703 u116 116),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5114 u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z5782 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R Z6804 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4778 u12 12) u76 76),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3320,Z6928,Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z4873 u12 12) u76 76),Z758,Z758⟩,⟨Z1729,(R Z5401 u112 112),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6252,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,(R Z7105 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7540,(R u65 Z71 65)⟩,⟨Z1041,(R Z5035 u127 127),Z1041,Z1041⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5686 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,Z6664,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4590,(R Z7764 u116 116),(R u7 Z342 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5168 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,(R Z5810 u127 127),Z2177,Z2177⟩,⟨(R u57 Z3030 57),(R Z6832 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5285 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2380 126),(R Z6024 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,(R (R Z6975 u85 85) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4890 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R Z5430 u127 127),Z1756,Z1756⟩,⟨Z2611,(R Z6324 u99 99),Z2611,Z2611⟩,⟨Z3570,(R Z7168 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R Z7581 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R Z5058 u84 84),Z1118,Z1118⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5707 u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2854,(R Z6724 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),(R Z4732 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5187 u84 84),Z1358,Z1358⟩,⟨Z2222,(R Z5837 u127 127),Z2222,Z2222⟩,⟨(R Z3095 u58 58),(R Z6865 u99 99),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z653,(R (R (R Z4819 u12 12) u76 76) u112 112),Z653,Z653⟩,⟨(R u96 Z1582 96),Z5307,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2425 u15 15),Z6092,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3422,(R Z7032 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z911 u84 84),(R Z4913 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1818,(R Z5489 u112 112),Z1818,Z1818⟩,⟨(R Z2665 u99 99),(R Z6396 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3632,Z7262,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7297,(R u1 Z7 1)⟩,⟨(R Z916 u84 84),Z4923,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u40 Z1823 40),Z5496,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2671,Z6412,Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R Z7590 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u85 85),(R Z5065 u84 84),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u7 Z1996 7),(R Z5725 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6735,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4741 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5193,Z1372,Z1372⟩,⟨(R Z2239 u99 99),(R (R Z5842 u112 112) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3121 u116 116),(R Z6879 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1637 96),(R Z5312 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6116,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3430,Z7058,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7421 u116 116),(R u65 Z28 65)⟩,⟨Z971,Z4956,Z971,Z971⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5553,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2687,Z6496,Z2687,Z2687⟩⟩,⟨⟨Z295,(R (R (R Z4022 u12 12) u76 76) u112 112),(R Z7628 u116 116),Z295⟩,⟨Z1195,(R Z5096 u84 84),Z1195,Z1195⟩,⟨(R u40 Z2055 40),(R Z5754 u112 112),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2945 57),Z6779,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1394,(R Z5228 u112 112),Z1394,Z1394⟩,⟨(R Z2268 u12 12),Z5860,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3231,Z6898,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4862 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z5375 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z7087,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R Z7508 u85 85),(R u1 Z44 1)⟩,⟨Z987,Z5007,Z987,Z987⟩,⟨Z1911,(R Z5585 u127 127),Z1911,Z1911⟩,⟨(R u126 Z2803 126),Z6588,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R Z7739 u116 116),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5136 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,Z5790,Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z6810,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5270 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2326,Z5976,Z2326,Z2326⟩,⟨Z3326,(R Z6939 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z4878 u12 12) u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1740,(R Z5414 u127 127),Z1740,Z1740⟩,⟨Z2576,Z6272,Z2576,Z2576⟩,⟨Z3545,(R Z7126 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z157,Z3787,(R Z7548 u99 99),Z157⟩,⟨Z1076,(R (R Z5041 u112 112) u127 127),Z1076,Z1076⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨Z2836,(R Z6704 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),Z4636,(R Z7799 u99 99),(R u71 Z363 71)⟩,⟨Z1316,(R (R Z5174 u84 84) u112 112),Z1316,Z1316⟩,⟨Z2187,(R Z5819 u112 112),Z2187,Z2187⟩,⟨(R u121 Z3046 121),(R Z6841 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R (R Z4804 u12 12) u76 76),Z631,Z631⟩,⟨(R u126 Z1546 126),(R Z5291 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6040,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z6992,Z3382,Z3382⟩⟩,⟨⟨Z877,(R (R (R Z4897 u12 12) u76 76) u127 127),Z877,Z877⟩,⟨Z1761,Z5462,Z1761,Z1761⟩,⟨Z2623,Z6352,Z2623,Z2623⟩,⟨Z3589,Z7206,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7316,(R u1 Z15 1)⟩,⟨Z926,Z4931,Z926,Z926⟩,⟨Z1827,(R Z5505 u127 127),Z1827,Z1827⟩,⟨Z2675,Z6440,Z2675,Z2675⟩⟩,⟨⟨Z247,Z3841,(R Z7595 u116 116),Z247⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5735 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 (R u40 Z2886 40) 64),(R Z6741 u99 99),(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨Z440,(R (R Z4745 u12 12) u76 76),Z440,Z440⟩,⟨Z1378,Z5206,Z1378,Z1378⟩,⟨Z2243,(R (R Z5846 u112 112) u127 127),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z682,(R (R Z4846 u12 12) u76 76),Z682,Z682⟩,⟨(R u96 Z1644 96),Z5321,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6136,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3446,(R Z7066 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨Z975,(R Z4965 u127 127),Z975,Z975⟩,⟨Z1871,(R Z5559 u112 112),Z1871,Z1871⟩,⟨Z2719,Z6524,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R Z7636 u85 85) u99 99),(R u7 Z302 7)⟩,⟨(R Z1207 u32 32),(R Z5103 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2093 57),(R Z5768 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),Z6793,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z491,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z491,Z491⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨Z2282,Z5864,Z2282,Z2282⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6907,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4866 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5383 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6224,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,(R Z7093 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z992,Z5018,Z992,Z992⟩,⟨Z1922,(R Z5665 u112 112),Z1922,Z1922⟩,⟨(R u126 Z2812 126),(R Z6604 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4380,(R Z7746 u116 116),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5150 u84 84) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5795 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z545,(R (R Z4790 u12 12) u76 76),Z545,Z545⟩,⟨(R Z1497 u85 85),Z5277,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2336,Z5992,Z2336,Z2336⟩,⟨Z3351,Z6955,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5421,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6296,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3550,Z7134,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3801,Z7561,(R Z164 u3 3)⟩,⟨Z1088,Z5047,Z1088,Z1088⟩,⟨(R Z1974 u104 104),Z5698,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2842,Z6715,Z2842,Z2842⟩⟩,⟨⟨(R Z386 u104 104),(R Z4655 u112 112),(R (R Z7828 u99 99) u116 116),(R Z386 u104 104)⟩,⟨Z1337,(R Z5180 u84 84),Z1337,Z1337⟩,⟨Z2196,(R Z5827 u127 127),Z2196,Z2196⟩,⟨(R u121 Z3059 121),(R Z6849 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z641,(R (R Z4808 u12 12) u76 76),Z641,Z641⟩,⟨Z1568,(R Z5296 u112 112),Z1568,Z1568⟩,⟨Z2404,(R Z6056 u85 85),Z2404,Z2404⟩,⟨Z3388,(R Z6999 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z895,(R (R Z4901 u12 12) u76 76),Z895,Z895⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨Z2652,Z6364,Z2652,Z2652⟩,⟨Z3596,Z7224,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R (R Z7381 u99 99) u116 116),(R u65 Z20 65)⟩,⟨(R Z942 u3 3),Z4941,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u40 Z1831 40),Z5533,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2679,(R Z6456 u85 85),Z2679,Z2679⟩⟩,⟨⟨Z269,Z3866,(R Z7605 u99 99),Z269⟩,⟨(R u7 Z1141 7),(R (R Z5081 u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2041 40),Z5741,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2908,Z6750,Z2908,Z2908⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1385,(R Z5215 u112 112),Z1385,Z1385⟩,⟨Z2248,(R Z5850 u112 112),Z2248,Z2248⟩,⟨(R u126 Z3204 126),(R Z6889 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z691,(R (R (R Z4852 u12 12) u76 76) u112 112),Z691,Z691⟩,⟨(R (R u96 Z1655 96) u128 128),Z5359,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2461,Z6168,Z2461,Z2461⟩,⟨Z3454,Z7074,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7492,(R u1 Z36 1)⟩,⟨Z979,(R Z4972 u112 112),Z979,Z979⟩,⟨Z1888,Z5563,Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6544 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z4092,(R Z7651 u85 85),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨(R u96 Z1228 96),(R Z5110 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2112 121),(R Z5772 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),(R Z6799 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4774 u12 12) u76 76),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u96 Z1427 96),(R Z5257 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5870 u127 127),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3317,Z6922,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4870 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5397 u112 112),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6240,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,(R Z7100 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7535,(R u65 Z68 65)⟩,⟨Z1030,(R Z5028 u127 127),Z1030,Z1030⟩,⟨(R u40 Z1928 40),Z5678,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2818 126),(R Z6644 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4420 u127 127),(R Z7753 u99 99),(R u7 Z339 7)⟩,⟨Z1282,(R (R Z5158 u84 84) u112 112),Z1282,Z1282⟩,⟨Z2164,(R Z5800 u112 112),Z2164,Z2164⟩,⟨Z3018,(R (R Z6827 u85 85) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z609,(R (R Z4795 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 Z1533 126),Z5281,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3357,Z6961,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5426,Z1753,Z1753⟩,⟨(R Z2607 u116 116),Z6312,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3566,(R Z7143 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3809,(R Z7568 u85 85),(R Z189 u76 76)⟩,⟨Z1113,(R Z5053 u127 127),Z1113,Z1113⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5704 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2850,(R Z6719 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4672 u112 112) u127 127),(R Z7849 u116 116),(R u1 Z398 1)⟩,⟨Z1346,(R Z5184 u84 84),Z1346,Z1346⟩,⟨Z2207,Z5832,Z2207,Z2207⟩,⟨(R u64 Z3088 64),Z6860,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z650,(R (R Z4815 u12 12) u76 76),Z650,Z650⟩,⟨(R (R Z1578 u15 15) u32 32),Z5303,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2415,Z6072,Z2415,Z2415⟩,⟨Z3415,(R Z7014 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z908,(R Z4905 u84 84),Z908,Z908⟩,⟨(R Z1789 u3 3),Z5484,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6380,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3611,Z7254,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,Z7408,(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4947,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 Z1836 40),Z5542,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2683,(R Z6472 u85 85),Z2683,Z2683⟩⟩,⟨⟨Z289,Z3886,(R (R Z7616 u99 99) u116 116),Z289⟩,⟨(R u7 Z1148 7),(R (R Z5087 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2048 40),(R Z5746 u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6762 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z483,(R (R (R Z4756 u12 12) u76 76) u84 84),Z483,Z483⟩,⟨Z1390,(R Z5221 u127 127),Z1390,Z1390⟩,⟨Z2256,Z5855,Z2256,Z2256⟩,⟨(R (R u126 Z3210 126) u128 128),Z6893,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z701,(R (R Z4857 u12 12) u76 76),Z701,Z701⟩,⟨Z1659,Z5367,Z1659,Z1659⟩,⟨(R u40 Z2472 40),Z6184,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3470,(R Z7083 u85 85),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,Z7498,(R u1 Z40 1)⟩,⟨Z983,Z5000,Z983,Z983⟩,⟨Z1897,Z5578,Z1897,Z1897⟩,⟨(R Z2767 u85 85),Z6568,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4124 u84 84),(R Z7715 u99 99),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R Z5131 u84 84) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z5785 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),Z6805,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4779 u12 12) u76 76),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1458,Z5265,Z1458,Z1458⟩,⟨(R (R Z2316 u46 46) u61 61),Z5960,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,Z6932,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R (R Z4874 u12 12) u76 76),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1734,(R (R Z5402 u112 112) u127 127),Z1734,Z1734⟩,⟨(R u121 Z2551 121),Z6256,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,(R Z7107 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,Z7542,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5036 u112 112),Z1044,Z1044⟩,⟨Z1955,(R Z5687 u112 112),Z1955,Z1955⟩,⟨Z2828,(R Z6668 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4595 u112 112),(R Z7766 u116 116),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5169 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,(R Z5815 u127 127),Z2180,Z2180⟩,⟨(R u57 Z3031 57),Z6835,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4799 u12 12) u76 76),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5287,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2382 126),Z6028,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z6978 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4891 u12 12) u76 76),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1757,(R Z5447 u112 112),Z1757,Z1757⟩,⟨(R Z2612 u116 116),Z6328,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3572,(R Z7170 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3824,Z7584,(R (R Z193 u76 76) u84 84)⟩,⟨Z1119,(R Z5059 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5710 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,(R Z6729 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4734 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R (R Z5189 u84 84) u127 127),Z1363,Z1363⟩,⟨Z2228,(R Z5838 u112 112),Z2228,Z2228⟩,⟨Z3107,(R Z6866 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z654,(R (R Z4821 u12 12) u76 76),Z654,Z654⟩,⟨(R (R Z1605 u87 87) u127 127),Z5308,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2426 u15 15),Z6100,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3424,Z7039,Z3424,Z3424⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4914 u84 84) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z1819 40),(R Z5490 u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2667,Z6400,Z2667,Z2667⟩,⟨Z3633,(R Z7263 u116 116),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40718 ok40718)
