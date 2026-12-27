import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 828759098391920660) (lf 57349)) (node (lf 2617548835) (lf 14227767307) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 116553870131252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 1035947767908483158) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205152083120300038) (lf 3359091) (lf 7010528444612839030810) (lf 9740205152083120300038)) (node (lf 11745452195) (lf 85765531271196) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 102263037575222) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538181550126) (lf 101166210785318) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1450129) (lf 9328721960) (lf 936849888703545382) (lf 1450129)) (node (lf 11215841098488869093392) (lf 954857684640038952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 1035930175722405946) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 6272631650169745866760) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 125351036895243) (lf 999907981276201030) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 1032232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123160269275294) (lf 125351037157448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244315) (lf 5534689831825006821388) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3244369) (lf 8560181044298291658772) (lf 1597573)) (node (lf 29139809902627) (lf 1008926172627337306) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745223) (lf 5100863540) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 9150593986731289870426) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 6494001601647080685604) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 1026906483658768412) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123159329751184) (lf 8456306742) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007267) (lf 1103500669115629636) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 94561624227851) (lf 8191246172719034187814) (lf 14161240211)) (node (lf 12550824083) (lf 102258474139688) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 954868679756546112) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 7453232278088559411208) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279038238836817932) (lf 12482723851) (lf 8560181067388035842110) (lf 1279038238836817932)) (node (lf 12953575613) (lf 1026915279751790636) (lf 12953575613) (lf 12953575613)) (node (lf 123709890961617) (lf 981901273039798348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 6272568601973985820684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 6494001593950499291158) (lf 4630585349)) (node (lf 56628540203047) (lf 123154631475296) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1026937269984591924) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 126459138850916) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647199) (lf 85771235524636) (lf 8191147092427720228900) (lf 647199)) (node (lf 8707655931444491223180) (lf 981870486714155036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 119855223881782) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 105557411659787) (lf 972878686393663536) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 116553870278696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 954868682575216704) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 116553870278667) (lf 8560262135479863541828) (lf 2080595991)) (node (lf 4765294659) (lf 94566456295468) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 123153758814284) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 828759097855049740) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3457381) (lf 7969885235038023893014) (lf 1105927)) (node (lf 57727649128485) (lf 85765531172892) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 15301640244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857723248810) (lf 1103463281961631756) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695919) (lf 1008892087766876188) (lf 8560262117887677497380) (lf 1695919)) (node (lf 11879702695) (lf 119857237147676) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 8265006138411358617658) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1515669) (lf 8456142859) (lf 8560262124484747264048) (lf 1515669)) (node (lf 855786745484361882) (lf 123151745466408) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832803997) (lf 5771984968) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 1302685) (lf 119856096297036) (lf 7969930299621600002122) (lf 1302685)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 119860995244116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 7969930265536739541004) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 936849887495585812) (lf 548869)) (node (lf 87650737709102135901454371) (lf 123154362794070) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 113263053914246) (lf 8456159284) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407277777123) (lf 15033172054) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 221195) (lf 3252619) (lf 936849887898239002) (lf 221195)) (node (lf 1417261) (lf 85767007666204) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1008911876090232886) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 1103509463463952426) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 9060401192) (lf 1071957877524906022) (lf 1543675923)) (node (lf 106114751766673) (lf 11543085096) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 981886981804605498) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711434936395595868) (lf 7231862342004387381256) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120409073885339) (lf 442379) (lf 972891881070067792) (lf 120409073885339)) (node (lf 105565935583406) (lf 94562832252972) (lf 105565935583406) (lf 105565935583406)) (node (lf 12986944728738600517712) (lf 1008926169741606984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 6272559594774731063308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3375445) (lf 8560226080294565445652) (lf 1597575)) (node (lf 55528894308389) (lf 14630871130) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 123151745351732) (lf 57729796874309) (lf 57729796874309)) (node (lf 8781695141208057757862) (lf 126458467762266) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293049477) (lf 3539325) (lf 8560036937906308562980) (lf 95118293049477)) (node (lf 103915460059301) (lf 8412553052910864777244) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 622646) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 972891876573773904) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 954857684640038923) (lf 8781587019075087368230) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 125351036895272) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584816600607743361050) (lf 12885491776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018049) (lf 8781397851398063046664) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279072873654419468) (lf 105558217064459) (lf 8191291221909447508030) (lf 1279072873654419468)) (node (lf 12953575601) (lf 837764093791649836) (lf 12953575601) (lf 12953575601)) (node (lf 15101272273) (lf 116556688949324) (lf 15101272273) (lf 15101272273)) (node (lf 3162411) (lf 6493947545257412608012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 855785094336987158) (lf 2483200005)) (node (lf 95668720124038) (lf 15435874315) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698537163) (lf 119852807929908) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757367775272) (lf 136354877866086) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1187975) (lf 85770967253020) (lf 936849888569327652) (lf 1187975)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 123153758814262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 6051198663690790535176) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 5100699659) (lf 8560145030894435418160) (lf 10671546515)) (node (lf 94905178124557991190806554) (lf 8456306728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869853) (lf 8486511185782886891584) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 123154362794056) (lf 7969903275824812474438) (lf 6375596055)) (node (lf 13356277955) (lf 1026915279751970860) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 15435874380) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 882806691430170636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3408231) (lf 8191327228716233981974) (lf 581639)) (node (lf 10920940888539839889416) (lf 954848888546983964) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436465223) (lf 126452293746740) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 1103478675124649996) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 10469212171) (lf 7453250308979743342630) (lf 3288473613)) (node (lf 12819226795) (lf 125354795368476) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 9150449853951027707962) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 7231799291609604079624) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139157) (lf 5100716043) (lf 972881985465417790) (lf 14564139157)) (node (lf 12953559213) (lf 1008926169741606952) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 622664) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 7674737322161552801800) (lf 3326223) (lf 3326223))) (node (node (lf 1843359) (lf 125353654517836) (lf 8781623070961850581072) (lf 1843359)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497435301) (lf 123159530176596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 8191029990041315360788) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7305766418486741418004) (lf 286739)) (node (lf 15235063971) (lf 126452897726550) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 102263037575220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 15435874390) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 3449251) (lf 8191210137324945391642) (lf 1269899)) (node (lf 59926403964965) (lf 1035913683047710748) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 1116998268757737526) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 936845487771353136) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 125351036780555) (lf 8191210143922015158310) (lf 10134659219)) (node (lf 864788446912544912) (lf 105557411659816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900403601495457864) (lf 125356808634426) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2007277) (lf 8191093033839028895752) (lf 2007277) (lf 2007277))) (node (node (lf 6862900449933387776138) (lf 102263641669690) (lf 999917876880851032) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 11543150636) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401323098192) (lf 1117015860944044104) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3539285) (lf 6125012669280108625942) (lf 1335443)) (node (lf 125905692565637) (lf 1026943869671735392) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 116553870311476) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8486529217773582450784) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523466) (lf 3441023) (lf 7969759141945038684196) (lf 774704907479523466)) (node (lf 103915728511141) (lf 7822284264148849655836) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 116556688949302) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 5460866824533992112136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295408787) (lf 1008900880973791243) (lf 8781650069469870669862) (lf 14295408787)) (node (lf 34638307581975) (lf 864793387331960872) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 105558888251456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 7010555456314998652936) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1008911878707740736) (lf 7969885260326791331908) (lf 86322065875085)) (node (lf 12953559225) (lf 864785691555921964) (lf 12953559225) (lf 12953559225)) (node (lf 1859683) (lf 704588) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 7674584201973245181964) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 972878684648833046) (lf 11074084997)) (node (lf 1035923583015338118) (lf 126453166358630) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 8456421428) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 1103473177297993736) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302667) (lf 85771235721244) (lf 8191210142822503530532) (lf 1302667)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 15435874358) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 7010429355525432049672) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 5771788299) (lf 7674737344151785357360) (lf 12416376981)) (node (lf 105015911276715) (lf 125351037075496) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 125357211287616) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7674701293364533772296) (lf 3293449) (lf 3293449))) (node (node (lf 1564831) (lf 1138760) (lf 7969930297422576746566) (lf 1564831)) (node (lf 13624729795) (lf 8265096202707324796972) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971973) (lf 136347898544204) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 972878683977744396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3228009) (lf 6272640667264605274138) (lf 1630343)) (node (lf 10994466657705893576714) (lf 10469310492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 102259682132022) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 1103478676735262756) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 94567328481320) (lf 7305703377987562766374) (lf 5436219409)) (node (lf 16040583343) (lf 136349911810076) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 1008908577555447866) (lf 65426780905495) (lf 65426780905495)) (node (lf 136904835801273) (lf 8191029983444245594120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139145) (lf 9060401206) (lf 891820490707484740) (lf 14564139145)) (node (lf 1564735) (lf 15033172008) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1008922871206674504) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 7674755336560062316552) (lf 3162391) (lf 3162391))) (node (node (lf 12953297041) (lf 116557292945492) (lf 8781695136252470034526) (lf 12953297041)) (node (lf 116561454579844) (lf 1026915281496997932) (lf 116561454579844) (lf 116561454579844)) (node (lf 9003074083391570215076) (lf 1026937271729553492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473729) (lf 7305649324896429572116) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 7969876226739257507860) (lf 1106053)) (node (lf 12013887651) (lf 136348502523990) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1026926274868150324) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 136347898544214) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217707533) (lf 3187075) (lf 7969930273233320935450) (lf 42334217707533)) (node (lf 59926403915789) (lf 864776894657511452) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 123151745351734) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 114361558327376) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 327691) (lf 7674728331454972461094) (lf 10403111059)) (node (lf 3691421747) (lf 123151745187880) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 136351925076026) (lf 16711885013) (lf 16711885013)) (node (lf 1810621) (lf 828753600028393480) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539877081226) (lf 981886982677020730) (lf 7969876249829001691198) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 864785690750533676) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 15435874376) (lf 15101321433) (lf 15101321433)) (node (lf 3211559) (lf 7969660049559096819724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3178841) (lf 8191048005539336503318) (lf 1089541)) (node (lf 125355399856260) (lf 15033524320) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 622644) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 1035951068054077536) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 9060024331) (lf 7305703376888051138596) (lf 385041)) (node (lf 103915460010125) (lf 1008892084880998428) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 136347495612470) (lf 14698569923) (lf 14698569923)) (node (lf 958517) (lf 6493884492663606050824) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 11543863340) (lf 855785096081817648) (lf 117108525670533)) (node (lf 16711688377) (lf 1026926274868150312) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 954868679890862144) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 7969786148149640167432) (lf 3260675) (lf 3260675))) (node (node (lf 12684861581) (lf 12885426187) (lf 7969930296323065118788) (lf 12684861581)) (node (lf 17248559289) (lf 94563100852268) (lf 17248559289) (lf 17248559289)) (node (lf 1876195) (lf 119855223881804) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 828753600296828940) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 7969849206241004863510) (lf 13221601413)) (node (lf 26940786663433) (lf 1138814) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1026943867054456884) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906463915) (lf 1103490769484300296) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433735) (lf 85767678558219) (lf 8191246171619522560036) (lf 1433735)) (node (lf 4228243495) (lf 1035913683047989276) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 136347898544182) (lf 119311307415701) (lf 119311307415701)) (node (lf 16645021926) (lf 7969660047360073564168) (lf 16645021926) (lf 16645021926))) (node (node (lf 1777815) (lf 125353654517812) (lf 7969930285327948841008) (lf 1777815)) (node (lf 855787295844221098) (lf 1008922871206674472) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853205) (lf 136352327729216) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 116557561364556) (lf 8191327255104513048646) (lf 14966579355)) (node (lf 1613893) (lf 1008900880974135340) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 14227783764) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359035) (lf 7674728317161321299980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 7453232287984164061210) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 774704902915325980) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 1026922976333217846) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 999889285082234916) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 3624206347) (lf 855785095410728998) (lf 14026940557)) (node (lf 35737416622121) (lf 837764092583575592) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 116560715481146) (lf 53332287348821) (lf 53332287348821)) (node (lf 9187586568371679461560) (lf 7305604282303086018568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 50031738724379) (lf 119856096297014) (lf 999906881764573252) (lf 50031738724379)) (node (lf 34638576148527) (lf 1117018059967332392) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269373646) (lf 1117009263874179144) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293463) (lf 8191327221019652587528) (lf 3293463) (lf 3293463))) (node (node (lf 1843345) (lf 1008922874092453972) (lf 1843345) (lf 1843345)) (node (lf 125358554259588) (lf 11543756844) (lf 125358554259588) (lf 125358554259588)) (node (lf 61029942616103) (lf 14228111444) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560081965106489327636) (lf 90117)) (node (lf 2885984291) (lf 116556688949259) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 5771804724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 14630469718) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 79174032212100) (lf 3391859) (lf 7453250302382673575962) (lf 79174032212100)) (node (lf 12550791339) (lf 837755296490618908) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 105557948629046) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 134702523793446) (lf 16040911055) (lf 16040911055))) (node (node (lf 1712273) (lf 9060319272) (lf 972878685722574886) (lf 1712273)) (node (lf 11215908654132681342992) (lf 94563771711528) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 12482953274) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007725) (lf 6493992579054663139336) (lf 1007725) (lf 1007725))) (node (node (lf 102815008792731) (lf 125353654517814) (lf 1044943977549987910) (lf 102815008792731)) (node (lf 106115691405487) (lf 136347898544168) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610177917086) (lf 704584) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277083) (lf 5682263784414951669772) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3260753) (lf 7674755343157132083220) (lf 1138823)) (node (lf 55528894275619) (lf 1026940568519524363) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 116553870278708) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 1008926171754922074) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 828753601907441700) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 10469425180) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751184) (lf 116553870311478) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007219) (lf 1103509465208782916) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 94567328710700) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 102266595197074) (lf 105557411676200) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825608357357961290) (lf 105558888218688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 7674593206973476683784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279072873654468628) (lf 12483387450) (lf 8781541996272953114686) (lf 1279072873654468628)) (node (lf 106115691389105) (lf 11543167020) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305049) (lf 1008922871206674508) (lf 15101305049) (lf 15101305049)) (node (lf 3408169) (lf 828744804203675660) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 828753600967917590) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1035953267949748324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 14227767348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731139051561) (lf 1035953267077333092) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647215) (lf 85765531074571) (lf 8560081973902582349860) (lf 647215)) (node (lf 8707709976289488486540) (lf 1008892084881031196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133264076821) (lf 1026943867054456886) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523817079) (lf 7674476113383164837896) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777031044682629126) (lf 9060286516) (lf 999900284157935664) (lf 10256777031044682629126)) (node (lf 11585104751532957909018) (lf 125351037042728) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 12885606464) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 116557561364552) (lf 8781623064364780814404) (lf 4228112411)) (node (lf 5033730115) (lf 954857684640301100) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1035953265466703948) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7010555458514021908492) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3506533) (lf 8560181045397803286550) (lf 73735)) (node (lf 57727112224777) (lf 837755296490520604) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 1117018059967332404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723052202) (lf 666609718919331852) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7600842271574581133446) (lf 1026906483658555403) (lf 8560289139485441769508) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 8412580091001303466042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988130267224) (lf 6493929528659879837704) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1777813) (lf 102258474139659) (lf 882809992917844030) (lf 1777813)) (node (lf 12953559227) (lf 125351037157416) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 119852807848008) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303))) (node (node (lf 12953313437) (lf 123151745384459) (lf 8191291228506517274698) (lf 12953313437)) (node (lf 55531042021381) (lf 119858310889516) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307766132933) (lf 9150566961834990714964) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244351) (lf 8191291194421656813580) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 972878684514615316) (lf 155659)) (node (lf 11208532131) (lf 123151745466379) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 864793387331960884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 1117015860944044118) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 3375481) (lf 999900282681540634) (lf 352267)) (node (lf 26941055131685) (lf 954848888547082268) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1026926274868150326) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 1103489672657010736) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 119852807553035) (lf 7305766428382346068006) (lf 1812111379)) (node (lf 864788446912544912) (lf 1116987273641295912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 8412724206189379584058) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 7305649318299359805448) (lf 2105581) (lf 2105581))) (node (node (lf 120407194820755) (lf 1138742) (lf 999913478834339920) (lf 120407194820755)) (node (lf 105565935583390) (lf 94563100688428) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401457348696) (lf 14630469704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 6493920523659648335884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3391829) (lf 8191327227616722354196) (lf 1204363)) (node (lf 55528894341157) (lf 119855223881739) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 125351037042740) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076843046387410583718) (lf 1035947769519194202) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 7010528450110397169700) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 102265050841116) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 8456339510) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 972891876976427088) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 954857688331354156) (lf 8191327237512327004198) (lf 10182836931262867980292)) (node (lf 1387172460461588500) (lf 126450682740776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825607806998102042) (lf 1116998268757803072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248821441) (lf 6494019600652427411464) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361557) (lf 954868679756480523) (lf 8191327250706466537534) (lf 10537361557)) (node (lf 141300197744817) (lf 8264979109117012951084) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821465) (lf 123151745466444) (lf 17248821465) (lf 17248821465)) (node (lf 3195179) (lf 828747003226963980) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 882806692101259286) (lf 4630683653)) (node (lf 1035923583015338118) (lf 15436177510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 123151745466420) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 15436071014) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 85766739034123) (lf 972878685588357156) (lf 1302673)) (node (lf 3288719403) (lf 85770363306012) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1035953265466703926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 6124985639985762959368) (lf 8523800679) (lf 8523800679))) (node (node (lf 86871553228934) (lf 9328754740) (lf 7305793455477668479024) (lf 86871553228934)) (node (lf 105016045559979) (lf 116553870311464) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 123158187999296) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 1044936277747367944) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 123151745351691) (lf 8191264204709729747014) (lf 6375858207)) (node (lf 13624713411) (lf 11543347244) (lf 13624713411) (lf 13624713411)) (node (lf 59930430972003) (lf 126452293746764) (lf 59930430972003) (lf 59930430972003)) (node (lf 3473717) (lf 891813890684928012) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3424615) (lf 6272631660065350516762) (lf 1122439)) (node (lf 10920940892388331913224) (lf 981870486713860124) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376005711) (lf 16643981364) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 909804098797781004) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 10470121500) (lf 8191120071929467584550) (lf 5435957261)) (node (lf 16040452267) (lf 1026906485403975708) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 1035930175722291258) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 7305586267904576503816) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1515657) (lf 116557292929078) (lf 999903583229689918) (lf 1515657)) (node (lf 12953559197) (lf 14630469672) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001951) (lf 8456339528) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178773) (lf 7969885227341442498568) (lf 3178773) (lf 3178773))) (node (node (lf 1286289) (lf 126453166161996) (lf 8560289163674697580624) (lf 1286289)) (node (lf 125908377182403) (lf 1008900882987483180) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229124) (lf 9150593983432754987092) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375425) (lf 6125057704176870785044) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 8191210134026410508308) (lf 548883)) (node (lf 11476983971) (lf 126453166162006) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 105558217064500) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 126452293746774) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 3473785) (lf 7674728324857902694426) (lf 1400971)) (node (lf 59926403964941) (lf 10469408796) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553310987325458780586000) (lf 105561572507702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007699) (lf 1103509463866605616) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 125353654517800) (lf 8560145025396877279270) (lf 10403094675)) (node (lf 105564995960976) (lf 4832264232) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900407449987498056) (lf 1026922978078392378) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007229) (lf 8560027915313891016712) (lf 2007229) (lf 2007229))) (node (node (lf 8043492070650799079562) (lf 102259682131979) (lf 1044953873154637912) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1116987273641361452) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 123153758814280) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359011) (lf 7305577262904345001996) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597587) (lf 3359063) (lf 6272586621870053474326) (lf 1597587)) (node (lf 94569074278532) (lf 1035951068658057312) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 123151745384500) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755045) (lf 125359358771296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907278172292) (lf 3473791) (lf 828759099465662500) (lf 774704907278172292)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 123151745466422) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 6051162634893771505672) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 1026915282369413164) (lf 7010555475006696325162) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 1008908577555300392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 1008911876090331200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7231916385199915925512) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1008911876090232843) (lf 8191246189211708604484) (lf 103914386186381)) (node (lf 12953559217) (lf 8412580083304722071596) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 1008926169741606988) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 7969732107153134878732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 999900282413105174) (lf 13221568645)) (node (lf 26940786663461) (lf 16643981323) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 1008926169741606964) (lf 59928551710789) (lf 59928551710789)) (node (lf 16644907238) (lf 1103478674856214536) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433739) (lf 954848888546885643) (lf 8560145024297365651492) (lf 1433739)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 126452293746742) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 119852807651339) (lf 7969885249331675054128) (lf 14563860629)) (node (lf 105015911276699) (lf 622632) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 1026926276613275712) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7969849198544423469064) (lf 3326217) (lf 3326217))) (node (node (lf 1826975) (lf 136348502523976) (lf 8191291226307494019142) (lf 1826975)) (node (lf 14161600707) (lf 8412670155297269645356) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 981901273039814740) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408183) (lf 999900281742016524) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3309929) (lf 828753601236353050) (lf 1122313)) (node (lf 10994520702001000833034) (lf 85770363011100) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731147) (lf 954865381221548086) (lf 7449731147) (lf 7449731147)) (node (lf 1941677) (lf 792723702625468452) (lf 1941677) (lf 1941677))) (node (node (lf 9731940489) (lf 3489988619) (lf 7674638259462424887334) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 10470015004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 12482871354) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360920) (lf 6125012661583527231496) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878684649324680) (lf 5771804683) (lf 909834889216999492) (lf 972878684649324680)) (node (lf 35738356244535) (lf 123153758814248) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1026937269984591944) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 7969930263337716285448) (lf 3211543) (lf 3211543))) (node (node (lf 15100780689) (lf 116554004594699) (lf 15100780689) (lf 15100780689)) (node (lf 125357547602052) (lf 126455380754476) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041038983332) (lf 126458065109076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 7674584206371291693076) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 7674737328758622568468) (lf 1138821)) (node (lf 15235113123) (lf 9060728918) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 1035933474257109044) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 8412724223781565628506) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 3219847) (lf 8191291202118238208026) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 85767007682588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15034097870) (lf 125351037042742) (lf 15034097870) (lf 15034097870)) (node (lf 679987) (lf 118759604838488) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1138728) (lf 7969876236634862157862) (lf 12013723795)) (node (lf 3959857203) (lf 426024) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 12483280954) (lf 16711950553) (lf 16711950553)) (node (lf 1153055660864929980) (lf 7010510420318724866056) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1286173) (lf 1026922976333217803) (lf 7674737351848366751806) (lf 1286173)) (node (lf 21475369008) (lf 94562832269356) (lf 21475369008) (lf 21475369008)) (node (lf 141302345490641) (lf 126452293746760) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3277145) (lf 6125057705276382412822) (lf 872488965)) (node (lf 1026915284114751620) (lf 1117015861950873696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 8456339508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 136354475212896) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 9060139019) (lf 7453277329477995986980) (lf 647185)) (node (lf 130303739076749) (lf 10469572636) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 8456421430) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 828739306377019400) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 3624304651) (lf 882806693846089776) (lf 954848892909928580)) (node (lf 16644571321) (lf 12885426216) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253801626) (lf 8265096213702441074752) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3285391) (lf 8191147077034557440008) (lf 3285391) (lf 3285391))) (node (node (lf 14832345229) (lf 1116998269764829248) (lf 8191291225207982391364) (lf 14832345229)) (node (lf 17248559281) (lf 94563771940908) (lf 17248559281) (lf 17248559281)) (node (lf 15369789635) (lf 1026943867054456908) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 828755799320117260) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 8191210135125922136086) (lf 11074183301)) (node (lf 57727649128487) (lf 136348771008632) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140365) (lf 15033172020) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040878283) (lf 936823497538797576) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695879) (lf 85771235803164) (lf 7969930278730879074340) (lf 1695879)) (node (lf 7449468967) (lf 10469687324) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 864793387868880954) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 8191020976244990836744) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 126452897726516) (lf 8191291214212866113584) (lf 12416376969)) (node (lf 855787295844221082) (lf 1026937269984591912) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 12885934144) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 5771984907) (lf 8560262136579375169606) (lf 12819095703)) (node (lf 46734412161093) (lf 1026915279752052780) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 1117009263874195540) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391803) (lf 7969876222341210996748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 8191102050933888303130) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 8264916049926136627228) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 1035930175722176566) (lf 14027448523) (lf 14027448523)) (node (lf 1648378493358686254) (lf 1103509463061299236) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187977) (lf 9328574504) (lf 882806693175001126) (lf 1187977)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 954865384040333370) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854496202495295672) (lf 7674539163777948139528) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738740763) (lf 123154362794038) (lf 1044942878038360132) (lf 50031738740763)) (node (lf 69823216705591) (lf 125352782102568) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 116556688949320) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 8560262102494514708488) (lf 3326231) (lf 3326231))) (node (node (lf 1843393) (lf 1026937269984591883) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 105557411676212) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1117009264277127252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 7305658332095684329492) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 855785094202769428) (lf 155653)) (node (lf 6644080675) (lf 119852807929867) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 125351036895284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 1026943867054456918) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1138699) (lf 3424627) (lf 855785094605422618) (lf 1138699)) (node (lf 12550758563) (lf 864776894657495068) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 105558217064502) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 1103489671985922086) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 9328754728) (lf 999900283486847014) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 1008900880973791272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 102263037804602) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007709) (lf 828752500516749320) (lf 1007709) (lf 1007709))) (node (node (lf 102814874558611) (lf 126452897726518) (lf 936859785516154954) (lf 102814874558611)) (node (lf 106115691405471) (lf 94561624293420) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 136347495612488) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 6051198665889813790732) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3293521) (lf 7969930269934786052116) (lf 1204359)) (node (lf 29140078370853) (lf 1035947770391609434) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 5771952180) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 125358956118106) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95117487743109) (lf 3473789) (lf 7305658340891777351716) (lf 95117487743109)) (node (lf 103915728511147) (lf 85770363125788) (lf 103915728511147) (lf 103915728511147)) (node (lf 15034097808) (lf 123151745384502) (lf 15034097808) (lf 15034097808)) (node (lf 2023651) (lf 1103509465343000646) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 94563100622859) (lf 7969930279830390702118) (lf 1220629)) (node (lf 1387172460461703204) (lf 4832280616) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357961242) (lf 1008911876090298432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544365527102) (lf 7969741112153366380552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279072873654468620) (lf 102263910547514) (lf 7969903271426765963326) (lf 1279072873654468620)) (node (lf 12953575609) (lf 94566456148012) (lf 12953575609) (lf 12953575609)) (node (lf 15101305041) (lf 14227767372) (lf 15101305041) (lf 15101305041)) (node (lf 3457321) (lf 6051225687487578062860) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 7010510428015306260502) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 15301640203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 1117009263874179124) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500509225) (lf 136354743648356) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370723245044590002182) (lf 85771235541020) (lf 855785095276511268) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 1026906483658948636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 1035951066443415606) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 7969624018563054534664) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044239291965446) (lf 4832264203) (lf 1044936280431722544) (lf 10256777044239291965446)) (node (lf 11585104751532957843482) (lf 589864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 119859653066816) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 936849886690279432) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 9328836680) (lf 8560289157077627813956) (lf 6375596059)) (node (lf 5033746499) (lf 94563771973676) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 15301640268) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 7969786150348663422988) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3539301) (lf 7969930271034297679894) (lf 188423)) (node (lf 57727649128457) (lf 85766739132444) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 125352782102580) (lf 1695823) (lf 1695823)) (node (lf 129757540335786) (lf 1103473177566429196) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187857) (lf 1026906486276390940) (lf 828755801064947750) (lf 1187857)) (node (lf 16040468655) (lf 123155772080156) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 8486367067296275890234) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956300009) (lf 828744803935240200) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416360585) (lf 102263909990454) (lf 891817192172601406) (lf 12416360585)) (node (lf 12685107373) (lf 704552) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 123151745384520) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8781532959386884407304) (lf 3260687) (lf 3260687))) (node (node (lf 15100797085) (lf 123154631229516) (lf 8191327260602071187536) (lf 15100797085)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 8412724220483030745172) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277119) (lf 8191327223218675843084) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3424585) (lf 999900282278887444) (lf 286731)) (node (lf 11476967587) (lf 123154631229526) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 102259682132020) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108608643239) (lf 15301640278) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 3408249) (lf 1044936278955327514) (lf 614411)) (node (lf 26941055131661) (lf 1008892084880834588) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1035933474257109046) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1103490772168654896) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 123154362794024) (lf 7453340380972290916390) (lf 5570207763)) (node (lf 105564995961004) (lf 94566456066088) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691792317210438565960) (lf 123157785346106) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105565) (lf 7674584199774221926408) (lf 2105565) (lf 2105565))) (node (node (lf 120409073901723) (lf 864793387331960843) (lf 1044949475108126800) (lf 120409073901723)) (node (lf 864796144299262110) (lf 94563771777068) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348688) (lf 119855223881800) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 828743704692031500) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3424597) (lf 8560262109091584475156) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 119856096591962) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 589876) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 136354072559706) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702640716170477700) (lf 3383707) (lf 7453250307880231714852) (lf 702640716170477700)) (node (lf 103915460059277) (lf 837755301054070812) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933443) (lf 1026937269984591926) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 1103509466014089296) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 94567328825388) (lf 8560262118987189125158) (lf 10182981046450943836164)) (node (lf 34638307680279) (lf 442408) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350219) (lf 105561572573248) (lf 122610379350219) (lf 122610379350219)) (node (lf 141303889002688) (lf 7305676339897124077576) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537361549) (lf 105562176667712) (lf 8781695118660283990078) (lf 10537361549)) (node (lf 17248559295) (lf 102266124582956) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 125351037157452) (lf 17248821457) (lf 17248821457)) (node (lf 3244331) (lf 6493992581253686394892) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 891813891356016662) (lf 9463472261)) (node (lf 126455045701766) (lf 1117019160754192486) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 125351037157428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 16644030584) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433745) (lf 85771235688476) (lf 999900283352629284) (lf 1433745)) (node (lf 3288719399) (lf 8043735265026314502172) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 15301640246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 6493920521460625080328) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237141) (lf 116553870114827) (lf 7674728336952530599984) (lf 1237141)) (node (lf 105016045559963) (lf 119852807847976) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321741) (lf 9150593972437638709312) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 7231979435594699227144) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 123154631229512) (lf 8560199086184591867974) (lf 1302683)) (node (lf 14161584323) (lf 94566456328236) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 16643981388) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506485) (lf 909828289194442764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3457383) (lf 6493992588950267789338) (lf 1237127)) (node (lf 1400875) (lf 1008892084880736284) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1032244) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 1103473179177041956) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 85770362912779) (lf 828759099599880230) (lf 3288473609)) (node (lf 12819226791) (lf 126454307012636) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 12482838586) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956185273) (lf 7674521149379438624776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1777801) (lf 116553870131211) (lf 1044939579503476798) (lf 1777801)) (node (lf 12684992669) (lf 119855223881768) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701903) (lf 116554004594760) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 8191246156226359771144) (lf 3195157) (lf 3195157))) (node (node (lf 1581213) (lf 1105996) (lf 8781695128555888640080) (lf 1581213)) (node (lf 125908377182341) (lf 125355869110316) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229092) (lf 8486529211176512684116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408193) (lf 6493992585651732906004) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 7305793440084505690132) (lf 548899)) (node (lf 12013854883) (lf 1106006) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 954868679756480564) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 16643981398) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1663115) (lf 3506553) (lf 7969876230037792391194) (lf 1663115)) (node (lf 26941055082509) (lf 85770363109404) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 5100863542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007667) (lf 104465953628222) (lf 1007667) (lf 1007667))) (node (node (lf 12013707411) (lf 126453166161960) (lf 8781505954281794551846) (lf 12013707411)) (node (lf 105564995944592) (lf 5100699688) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930389) (lf 126456320278586) (lf 136904298930389) (lf 136904298930389)) (node (lf 1941725) (lf 6272640657369000624136) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539944263818) (lf 954865381221548043) (lf 1071975470918910040) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 94566456131628) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 15301640264) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3408215) (lf 828747003898052630) (lf 1597603)) (node (lf 125355869642914) (lf 15033491552) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 125351037075508) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498697) (lf 1026943868799320160) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139275) (lf 3506559) (lf 7010555471708161441828) (lf 139275)) (node (lf 130304007577765) (lf 864776898818342940) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 125351037157430) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 6124949611188743929864) (lf 958565) (lf 958565))) (node (node (lf 14295474325) (lf 1035922481624170540) (lf 7969786166841337839658) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 12482723880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 12885524544) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 7305703361494888349704) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1035933476472012864) (lf 8560181070686570725444) (lf 121506572230797)) (node (lf 12953526449) (lf 105564659515436) (lf 12953526449) (lf 12953526449)) (node (lf 6778806307) (lf 14630469708) (lf 6778806307) (lf 6778806307)) (node (lf 3375405) (lf 8191093036038052151308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1044936278686892054) (lf 10000375941)) (node (lf 22542605918217) (lf 16644137080) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 14630469684) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644907236) (lf 134702523547656) (lf 16644907236) (lf 16644907236))) (node (node (lf 1695883) (lf 954848892238331932) (lf 7674737337554715590692) (lf 1695883)) (node (lf 4228243499) (lf 954848891365916700) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 16643981366) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237129) (lf 123154631229492) (lf 8191246178216592326704) (lf 1237129)) (node (lf 105015911211163) (lf 8456339496) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 126456722931776) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 8191210127429340741640) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 9060728904) (lf 8560226107782356140102) (lf 10671579287)) (node (lf 15235342531) (lf 8486457131592242069548) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 1008922871206690900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 1044936278015803404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134925950981) (lf 3162479) (lf 7010510430214329516058) (lf 40134925950981)) (node (lf 10994520702000933650442) (lf 774704901304713244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 981886979388424246) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 101166076616740) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187981) (lf 9328558120) (lf 7969786164642314584102) (lf 1187981)) (node (lf 1450033) (lf 94561490010152) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 102263037722682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 6272586614173472079880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 9328836662) (lf 936856486981271620) (lf 1269787)) (node (lf 69823350956091) (lf 1035953265466703912) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 1035944469373550664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 8191291192222633558024) (lf 3227927) (lf 3227927))) (node (node (lf 15101075613) (lf 116557561380948) (lf 15101075613) (lf 15101075613)) (node (lf 1026937276495052932) (lf 1035922480751755308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1035944470984310868) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8191093040436098662420) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7969885233938512265236) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8456421387) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 12885426228) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 8486511200076538052698) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 8191327230915257237530) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 954848888547098652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329751184) (lf 126450682888246) (lf 123159329751184) (lf 123159329751184)) (node (lf 111830139851395718072385586) (lf 134705745166440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 136348502523944) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 3959873587) (lf 136347495333928) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 1116994970625966138) (lf 136354476007636) (lf 136354476007636)) (node (lf 69826438225983) (lf 7231871349203642138632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 1035930178205564986) (lf 7969885257028256448574) (lf 15944730714125)) (node (lf 106115691421881) (lf 94563100704812) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321425) (lf 16643981384) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 8559955859918876213260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3342681) (lf 6272631657866327261206) (lf 1409359877)) (node (lf 125355869642884) (lf 123154363039840) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527527676485877768) (lf 116554004594740) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 57731273269289) (lf 15033417824) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385035) (lf 9060401163) (lf 7674638258362913259556) (lf 385035)) (node (lf 6936768500368374268044) (lf 954848888547278876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981901281160872082) (lf 1008926169741606966) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 7231754255613330292744) (lf 2007269) (lf 2007269))) (node (node (lf 47832446984211) (lf 9328574516) (lf 891813893100847152) (lf 47832446984211)) (node (lf 1531963) (lf 105561572507688) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 116561118134336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 8560081958509419560968) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 9328754760) (lf 8560226106682844512324) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 981879282807144492) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789603) (lf 15033172044) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7010528436916257636364) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 7969876227838769135638) (lf 13221666949)) (node (lf 57727112241161) (lf 774704900767809564) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 123153758814260) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040681643) (lf 1103509461182251016) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433759) (lf 981870490002604060) (lf 8191291207615796346916) (lf 1433759)) (node (lf 7449600047) (lf 85770363387932) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 864793388137316410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164312) (lf 8559955857719852957704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563860617) (lf 425995) (lf 8560226095687728234544) (lf 14563860617)) (node (lf 855787295844155546) (lf 14227767336) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305045) (lf 1116998269160849472) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 7674728314962298044424) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 9328836684) (lf 8560289158177139441734) (lf 14966579351)) (node (lf 55530505183301) (lf 1035922479141011500) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 116556688965716) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440955) (lf 7674737324360576057356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 6494019610548032061466) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 8412490002516081475612) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 12482723894) (lf 14027448519) (lf 14027448519)) (node (lf 1648386740299874350) (lf 1103475378334548006) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 11879456905) (lf 102263909990440) (lf 891813892429758502) (lf 11879456905)) (node (lf 35737416572945) (lf 94562832187432) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 1008908577555529786) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 7969687068957837836296) (lf 1040507) (lf 1040507))) (node (node (lf 85231410240267290920763402) (lf 123151745204235) (lf 936857586492899398) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 15435874344) (lf 69823216672799) (lf 69823216672799)) (node (lf 123160269373598) (lf 119852807929928) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162395) (lf 8781623031379431981064) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880251736208) (lf 1026937272601968724) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630687899719) (lf 4832280628) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 1008926169741606998) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227973) (lf 7674593213570546450452) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 891813891221798932) (lf 286725)) (node (lf 2886000675) (lf 119856096297046) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 442420) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118569510) (lf 1035951066443415638) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 106507) (lf 3506547) (lf 891813891624452122) (lf 106507)) (node (lf 6862972516324592599178) (lf 85766739230748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 954868679756480566) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 1103496269055787046) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 116553870016523) (lf 1044936279760633894) (lf 1204243)) (node (lf 106114751783085) (lf 1026915279751708712) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 119859250413626) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 7010501413119470108680) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 126453166161974) (lf 1044946176573243466) (lf 120407060603027)) (node (lf 864796144299262110) (lf 864785690750517292) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 8456421448) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326235) (lf 6124985642184786214924) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3342673) (lf 8191291198819703324692) (lf 1335431)) (node (lf 55528357437477) (lf 14630469643) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 119852807815220) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394278) (lf 1026940570264436826) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 3506557) (lf 7969741127546529169444) (lf 95118293082253)) (node (lf 97318390292621) (lf 7084387479601361141788) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 125351037075510) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1103509465611436106) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465157) (lf 94567328743468) (lf 8560226090190170095654) (lf 29139004465157)) (node (lf 1387172460461703188) (lf 5771804712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357895706) (lf 1026926274868215872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018081) (lf 8560036922513145774088) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164980977407000588) (lf 105562176553024) (lf 7969930293024530235454) (lf 10478164980977407000588)) (node (lf 141300197744825) (lf 7084387488397454164012) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 1117009263874179148) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522857) (lf 6125012663782550487052) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 7305703369191469744150) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 15301959780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 116556688949300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282128667113555558440) (lf 15301853284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187979) (lf 864776894657298443) (lf 891813892295540772) (lf 1187979)) (node (lf 8707709976289488437388) (lf 10469605404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995510293) (lf 15033172022) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 5534689829625983565832) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 9328721972) (lf 8191210149419573297200) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 136347495497768) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 981890280339488832) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 972878683709308936) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 119852807815179) (lf 7674755370644922777670) (lf 4228112407)) (node (lf 6644359235) (lf 1008900880974053420) (lf 6644359235) (lf 6644359235)) (node (lf 1859747) (lf 125352782102604) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 855785093665898508) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3359079) (lf 8191291199919214952470) (lf 319495)) (node (lf 10920940892388331929636) (lf 85767007567900) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 15435874356) (lf 5436465227) (lf 5436465227)) (node (lf 130857051963562) (lf 765688910721662988) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1140957193) (lf 1035913685262712860) (lf 7010528451209908797478) (lf 1140957193)) (node (lf 11745452199) (lf 8486529180390187106332) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 105565599039546) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 7010438362724686807048) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14563844233) (lf 9060286518) (lf 936853188446388286) (lf 14563844233)) (node (lf 12685107357) (lf 8456421416) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701915) (lf 125351037075528) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 1581215) (lf 125351037075467) (lf 8560262142076933308496) (lf 1581215)) (node (lf 97926681079912863791333380) (lf 8486511174787770613804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8486511196778003169364) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 7231799298206673846292) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 1044936278552674324) (lf 548875)) (node (lf 12013838499) (lf 125353654517846) (lf 12013838499) (lf 12013838499)) (node (lf 126457663250566) (lf 12482723892) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805726957799) (lf 125352782102614) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155211) (lf 3424633) (lf 7969849208440028119066) (lf 1155211)) (node (lf 24741897609229) (lf 1026906483658752028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 12885426230) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1103496269726875696) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 123151745089547) (lf 7674701309857208188966) (lf 1812127763)) (node (lf 97318457409680) (lf 3624304680) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900407449987498068) (lf 1008908579568877626) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105533) (lf 7969732104954111623176) (lf 2105533) (lf 2105533))) (node (node (lf 120409073868947) (lf 864793392365174842) (lf 1071971072872398928) (lf 120409073868947)) (node (lf 105565935485086) (lf 1008900880973856812) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457315920) (lf 15033172040) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 7010429357724455305228) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490133) (lf 8560289130689348747284) (lf 1597579)) (node (lf 125905692565667) (lf 1026943867054456843) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 8456306740) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 14630764634) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 3408255) (lf 7674611236765148987428) (lf 774698310208405636)) (node (lf 130303739125901) (lf 864776895462899740) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933395) (lf 14227767350) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 1103509466550960216) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645083369476) (lf 981879282806915083) (lf 8560289140584953397286) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 8456159272) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 954868679756578880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 828759097586614280) (lf 3162371) (lf 3162371))) (node (node (lf 12684861595) (lf 981890281211904064) (lf 7674737355146901635140) (lf 12684861595)) (node (lf 106115557171377) (lf 837764097147093036) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 126450683002956) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260715) (lf 7010501415318493364236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 936849887629803542) (lf 10000343173)) (node (lf 126455515504774) (lf 126452897923174) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921925) (lf 704564) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638249700) (lf 1103472077786349576) (lf 15638249700) (lf 15638249700))) (node (node (lf 1695889) (lf 85767007469579) (lf 1044936279626416164) (lf 1695889)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 125352782102582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659209) (lf 9060401204) (lf 7969876242132420296752) (lf 10134659209)) (node (lf 103916399583387) (lf 123151745384488) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 1008911878103760960) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 7305766411889671651336) (lf 3260681) (lf 3260681))) (node (node (lf 1302679) (lf 1105992) (lf 8781560015069509140550) (lf 1302679)) (node (lf 15235326147) (lf 954857684774584364) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264549) (lf 1032268) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522869) (lf 936849886958714892) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3539303) (lf 8191093043734633545754) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1026906483658653724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 102259413696566) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 792723702222815268) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 85771236130844) (lf 7010555472807673069606) (lf 5435957257)) (node (lf 16040452263) (lf 1035913684658733084) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 102263037689914) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956054201) (lf 7969669054559328321544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1777849) (lf 116557561364534) (lf 1071961177267748926) (lf 1777849)) (node (lf 864795044787617948) (lf 1026943867054456872) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701855) (lf 981901273039798344) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227925) (lf 8560181037701221892104) (lf 3227925) (lf 3227925))) (node (node (lf 1843357) (lf 622603) (lf 8560289168072744091736) (lf 1843357)) (node (lf 125358554259650) (lf 9150611975841031946284) (lf 125358554259650) (lf 125358554259650)) (node (lf 9003056068993060733092) (lf 125358553464916) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440961) (lf 828752501322055700) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7674728321559367811092) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 704523) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 105558888153140) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288167) (lf 1032278) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3539321) (lf 7674737332057157451802) (lf 1155085)) (node (lf 59926672416805) (lf 837755296490635292) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502292496) (lf 5771952182) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 134703463465030) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1105960) (lf 7305793449980110340134) (lf 14161191059)) (node (lf 1466419) (lf 5771788328) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1035930177333149754) (lf 15101272277) (lf 15101272277)) (node (lf 1941693) (lf 6494001586253917896712) (lf 1941693) (lf 1941693))) (node (node (lf 8043618171440365453450) (lf 102260353220619) (lf 1044957171689521246) (lf 8043618171440365453450)) (node (lf 21475369022) (lf 837764092583657516) (lf 21475369022) (lf 21475369022)) (node (lf 141302345490649) (lf 125352782102600) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 7674512144379207122956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7010456384819777716246) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 15033171979) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 126450682921012) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498665) (lf 126458870415456) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253969) (lf 3539327) (lf 7231916400593078714404) (lf 253969)) (node (lf 130304007577741) (lf 85767007830044) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 704566) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 6272523563778688778248) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 11543085067) (lf 855785095679164458) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 102263037575208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 105561572606016) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3252619) (lf 7674638242969750470664) (lf 3252619) (lf 3252619))) (node (node (lf 10537312397) (lf 1035933476740448320) (lf 7674755369545411149892) (lf 10537312397)) (node (lf 141300197695665) (lf 864785694911365164) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 1117012562409111628) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 6272640659568023879692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 7305766419586253045782) (lf 11074117765)) (node (lf 57727112241189) (lf 1032203) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 119855223881780) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960203) (lf 1103489669972656136) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302663) (lf 85770967367708) (lf 7969885242734605287460) (lf 1302663)) (node (lf 7449468971) (lf 1026906483659030556) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 1032246) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515671) (lf 125351036878859) (lf 8560181059691454447664) (lf 1515671)) (node (lf 102816351084699) (lf 116554004594728) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1035933475868033088) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 8560145008904202862600) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 116553870311435) (lf 8781587036667273412678) (lf 12819095707)) (node (lf 14161633475) (lf 116559775957036) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1035944469373567060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 8191210129628363997196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 7305658335394219212826) (lf 40134926016521)) (node (lf 102816082665643) (lf 774704902646890524) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 1008908577555300406) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 909817292937314340) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 9060139048) (lf 8560081975002093977638) (lf 11879456909)) (node (lf 26941189365801) (lf 94561624227880) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777753) (lf 8265096210403906191418) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 7231817306008113594376) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 119852807667723) (lf 972885284000301124) (lf 32437673631771)) (node (lf 69823350956087) (lf 15301640232) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 14227767368) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 8560226073697495678984) (lf 3277079) (lf 3277079))) (node (node (lf 1581201) (lf 981901273039798283) (lf 1581201) (lf 1581201)) (node (lf 1026937276495052932) (lf 136350985551916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 136353669906516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 8191246162823429537812) (lf 1335429)) (node (lf 1351717) (lf 9329164374) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 105561572507700) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 123159932829786) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 6272640672762163413028) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 1008892084880850972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027440272) (lf 589878) (lf 14027440272) (lf 14027440272)) (node (lf 2023669) (lf 1103490773510832196) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 94561490010123) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 12550824099) (lf 8456142888) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 105558217130048) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 7305658325498614562824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237069845) (lf 12482723847) (lf 8191246185913173721150) (lf 51129237069845)) (node (lf 106115691421873) (lf 1008900880973873196) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821471) (lf 1032264) (lf 17248821471) (lf 17248821471)) (node (lf 3309863) (lf 8781316788803793485836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 6493992586751244533782) (lf 2483101701)) (node (lf 56628540153895) (lf 123153758814219) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485861384) (lf 1008922871206674484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 1117015861346893920) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 85771235426332) (lf 7969786163542802956324) (lf 385055)) (node (lf 8707709976289488486564) (lf 85767678951452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 14630469686) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7305541231908302716936) (lf 2007253) (lf 2007253))) (node (node (lf 47832447049751) (lf 102258474123275) (lf 936849889374634032) (lf 47832447049751)) (node (lf 34638576050203) (lf 5100863528) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 9150539929242110165056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 855785093397463048) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 116557292929096) (lf 8191327254005001420868) (lf 1302559)) (node (lf 1597507) (lf 11543314476) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1117015860944044108) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 7969759128750899150860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 7674737329858134196246) (lf 13221798021)) (node (lf 26940786647049) (lf 85765396955164) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 1035953265466703924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723248842) (lf 666609718516678668) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695903) (lf 1008892084880637963) (lf 8191327236412815376420) (lf 1695903)) (node (lf 11879702699) (lf 8265123215508996046876) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 7822284280641524072506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264583272) (lf 6051207670890045292552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220745) (lf 1138740) (lf 8191327243009885143088) (lf 1220745)) (node (lf 846779546229620890) (lf 116556688949288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 116553870311496) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 119852807847947) (lf 8781650087062056714310) (lf 14966841503)) (node (lf 55531042054213) (lf 11543429164) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 8265123246295321624660) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506491) (lf 7969885229540465754124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 828755800259641370) (lf 9740205152082650513412)) (node (lf 12550774955) (lf 94568469331996) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 1116994970222805046) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 1103478676869480486) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026940553) (lf 105562444922920) (lf 909828290939273254) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 94563100622888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 1026922976333447226) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 6125057697579801018376) (lf 1007707) (lf 1007707))) (node (node (lf 85232590831888008332066826) (lf 123154631229494) (lf 972886383511928902) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 16643981352) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 123151745466440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 8560289124092278980616) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 1035944471588290644) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 5100716084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 56631493189671) (lf 1026940568519524438) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342661) (lf 8560036929110215540756) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x994212873780c61cda9aac75f018908f611e824491072284441869c96430dd459052f180c6095401f8078a59f1d343e052bfa57e02023cfc06325e2212c3cf82430022001c96752f180c61d443bc92f08fcb21e43f2535385120c2a9a8c7750f011ec642587b0a69f0384251534d903a12623fec8890ff94d2e10682c290171fa4405534987460c4a39fc73f01894d1e02b82ab268b083411947618ec2031296bc33f018a4b5c0be534380c6039c04e807b26831d343ac426f867e09ba99fc54309621594292533d8aca38d298cc06f26314cbe06e932ea677022c137533984ce1e9444953178d664c5a99bc2fb07354cd61ba8394a66707240e392b106864cc645787db91421f6a3d7c8790f5d4cbe0658312a65b0404189532b904e1fa43ae440980e211f41e48408a65303dc159830aa64f0b8418952fb811e03dc15992faa64b223c3f7532385c20922990c6df263f1c2444688a1113d4c76133931b8f961e9643f87a48e871d0c417531985c24aea98bc6c30dbd4a664578841914221023ecd2990fb1223e448888ea62b1d9c062482b914220aa989c6b906360c9a950c39525421f62391c6cd0ad21c8a988c31b06494c3e0eb8390a61b0c741bd8342915722b445592b08edb1db444d874aa6171acc18d83430fb222b444586dea613120407152d5891a15fa3d5c0c525aa1eaa3d4c8990f514c1e1038601048d1e6e444879a8e9b22243a652fd80ce096497e530580ca03149758146a60722b43ec530181be0e4297fc6b9064a4abc36f52fd807a01e23abc89b0ead4b069608300a43b1a74384921d11014b263a3872290b71a74964885aa5f7015c05552f58116019c10392f504e24be63cc92e991361eaa3cbc06725e91cfe3af88990ea91cf640580c50e7e1da2398c7970f3e1cc439e874910124ba2402c76301891cde062875f0ec61cc439b8749100a4ba6974807ca5ef222440252f5840e0912979c3c509de1012978c079000a0502977c051245d4bb604a847b01c51cee39d80c48eeb22243ba52eb8eea22243b1473b8e761d92181c0c50ece0c0c3e1c73d0f854ba600484008ee322643b852e784522e42972c079257f031495f8748a5c70bb4970c06f04911dde43c87828e771cec3bb8140a5bf023c05652cda59a1e5a96ec1c102814b6e44c87968eff226c3bf52d9890a160a400c89910014b5e3bf92d591361d82969c2e307520e320cac09103294b463bb88790f394b3e0a080790ee24b3644c8748a597226c3b652c9915a2202963c73d0f3d08f63cf80c50e7a1d9a11ac235003e08f2962c20704854b0e17f92c1818a1efc95fc8990ebd4af603782ed2577082c12452b98d861c8495bd20b0db94ad603883c908194ace0108035046548a60299228a41b1c843a3c8ab0e8e227644e8708833302440cc47d78912160a1c5c6c324190e261c580dd07111d163a287d6a51f4a3c3ec4217842a085c35847438e862252958c6c30f9149fe93f87d8a55f22343e3c8a10f8d4ab617a8394a5571cc4954c81d09294a9e36883fd09e54a960708580a5271c242c69293113d4a8e1088036a5431d1c3f5529f841a4a7602b8236a5371b3c39152998e8e1fac1cb5297872e0cd494ac7eb0fa322b43e85293914221423e4c6fd0e451d063e483970e821fba948c8ab251f22b43e2528d864e492638492490f911b8635986e0a5170c6411f8332910b221434e52898f1a20b6448882c907f20fc4568788a50f211442b87dea50b20a4941c8ad107d4a0641f927f915a222a93ec7410faa0cd293dc4f3105220ce4568832a4f31e3493bc8910f9149d61b5871aa4e70ba414352718b121296447889110a5126e24d80cf094949be3678377066549b635b84fb09521322935c01d00660fc2934c20f041a0d7a154c20d05520a1a933c489248916b61e885aca4cb345431d8b34a4c7498c7b9841d1ed51bee39386faa4c749647bb84211ed14986180879711321efa92fc36506bd497624481dd0af5496e1b4871aa4b310cc20d8f6ea4af01c42044001801200140008469083613ac1ff814324ab201c929c8790eed102e20592518c161854358524f81aa036c01b524d8d6a176c925c70910be492644888a28423083c10886b0a48f01c42418408a05712340714fe9a0563fa4275901ea48b074c2bd52438dae1be2920c467092d48fe2b3858ca47b032406b81fca4771aec37d52398b3a48de23f84a2a46b0c4c919c0dd03f948c632a864f0dae1ac2041c06b01fa020a917c06b010548b608083b5062548ae17286868b5b0254241844c8b3716b42d2871a8b27166c2c9871aa44b02541e592248afb01c41e4840a8af315f406f8578a45301ac07f8082a44f074c2ce847f0afd489623d844ca44711f420452218e120e5444f88a10fd9487e2918709107e4876456889ca4371acc36f85d72433223442ec8a110b9485e14e92158e121ee443f88a4a427188412852118a861492907c6b30d861bf4315862f0c6219dc906c6df0e42482e4459209915a22aa903c1210325481635586a70c5618941778248a40348046f4920389fa3822900c5010a0e37628ffc6b30c8a142c37151fd8d661b2437051fb896a12dc01b51f98e020c741b9834084a3084c1738250a3ef150c37f85650962148a8fad1f5192e142c65951f58a02140c64c51f3847e099a36ec6b30db9) (ReplayFast.packedGroup 6 0x500e965812ca8030f249ffc48924ad4ff63be817ea7f700ec03c53f986360d029fbc5f50c9d4fd622c809ea7e700d411c53f1864a1f1c3f68394a7df050c9688246a7db050c00bd253002d0aee07a849e85730aec15c871aa7d70e9c38d53e98792495a9f3c3c907e14f9601a83f2a7c7215c3b48749101601f400483fea7c3498412253df825a4f760a187710ed54f6e2778146a7b30bc434353d78b2a128a9eac4c502594f4e9348232a7a3066c09d535182864d440bf53cf909619f29e6c1d126654f2e10387a904ea4f2619e8386a78f1f0c18253c58bea10429e1c33d02f94f06108823aa77f1d3403e5355891615f20dbc1b726a94d0e076843526854bce97987aca77b0f0420053bb809a4b7a160c48b01c50af6160871705794ee602b80f5057206e405553b7809a4ed607a80aea767179c1fa53b1867a0e4c1c3538b813a1d643a68078a70b0f241fa537f8ce60b0a9bcc70926d71fd41cb43cf879e0f343585363838a215a9afc057057602ba9abc05726ab03d496f534388da1252999c2f1071d4c36199930b8fa21f12983c89f10aa162297ac10309394bce3cd92c48e7f021c39f423d80ce08f2964c6fd25914ae6364930a881701c4205529b81e24e12931c08d26ad4966237937ea46b0704999473180d21cc2137c08b04dd4846077936a915b02349bc48a980d24c1a453c47125e52296043934287171bf41c548a38c62498a450c1012469226e038938a913311a49af4891810e4d8a444c2d325e9221e380930c910b1bf495c487f8dfa4a6a43ec43524b101f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808a571bfc29545278dfe149a291c6ff0a45176635a85d882fb02240be424380ce090a050c0870141028e04380a284e3022c138417f811205fa0c0c089030110060348400813b021c04e4445811a11121ffc06907fd10160348404880701a4201424780ce091a122c0670489051e0328146828701940a1414580ca05120a0c0650281110e0468442813f021c04f43298d720ca2193c6b9064d0cae35c832a899f1adc26744cd8d6e1332265c6b709950c9635c832484eb022c13a4447811a111a36fc6b30dbd1c7e37e871e86831c041a045298dfe14a2292c6ff0a4921ee37f921086931c041a443478e020d1a1a2c70106890d0e38083428dc71acc37144c98d6e1322390c6fd0e411c9637e872484e7022c13945db8d6a176a2eac6b50ba9175e35a85d690f32244442486b912221aa41bc891106d2036448880c8fab22443ea485f9122217a43ac8a1110d206645088188f6f22843db478b91421e2a39ac8890e6921c644488708edf22243b7485791324d52397c8990e5d204644c88748fef226440847f58fee1fd23f0c7f70fc11f3e3fb87ce8f7b1fdc3de47a78fee1e9a3c8c7f70f21215642b8854908b215c422482f90ae20ba3c7c8570f1d21b643f886c903721fc40d480f90fe203a430c87f10c11ce64568738841322b41044867915a219a3f4c7e910f921363f4884c907b1fa441e48278fd2209a3ffc7e90ffd212e425887a90e7212c439484990f2212241dc87910751cce44d87328ff7226c3fd479591361e52384c8a90e11227e4538708910f227c3844881914a1c223c9c8a30e111a76443869c8e73220434e42098f26082200bc739002d1cd639a80168e671ccc00b472f8e5e005a9d7c33f03860b541bf52c580ce4b1296ec10f00ca4b72991c06f26454c4635c9310a67f1bfc99f47238dfa1c8a939c09324e51bee35d86faa4871aec92142a981260aa2911c07124454eb60819238889b025422640b3811e02ca057c08f015d17b635e85eca42701bc909424d80de0932125c06f0495093e037824e850f024c14346f38d761bca26fc6bf09bd052e036814a8157023c05540b1811e02c22f5c6bd0bd517ce35e85f28bdf1af42f745f18d7a17c2272c6bf09c9138635f84e089bb1afc26e44e38d7e138a37ac6bb0de91be635d86f88def1aec37b52078122481a0c9c091032506460488190832f02440cb440d80e21032207c071081d491e1e89246a757014404153a981fe4bba128c06f04a14e9e2e280368f7321fc3dc52fd81da4bf29d2c253060110460388410a747074c2c153a18b321ebe0e985808f071ebc3c1539f8206127a3f3c84b0fcd1e7e0e3879e902f1fa440b477d91321df2124c06f006209229cec2c5273703dc189539980660fda95dc06f25754e5e105939585de4b82056c08f03da02b29c9c1cf01c54e4601a83f6a71f082c11c538d8196033c2c147ab8f5609d23b2c4890c5d03163b280c4a717041423e80e2a7130414553c47f01c51cfe39f80a0952f2a5c1bb8aa6a70f0b941895385883e12529c1c28906014aae04593048ebf0314955875ea70320043a4537f80c6023439e935ca6fb1dfc401537b81c20e423b3c0c50ece212c43d871d0cfd4de61e28446a58b0b4c96253779006204e44d8812a6eb024c16f80e2a6e7018c062875f11321d2403e800704794dc602f83f2a5d703149758142a6df03dc9b6c06f05c2038a9b5c42b09254da606780e1061d4d9e198879ea6cb0cc49825363807602829b0c0cf06254d5e076846f26ad4d762338063078a4d729afc06326bb107c2004763818a1d8c3a6807ca6b716a425147698ed203121c0c71d07014d663a68820a6af)) (q (ReplayFast.packedGroup 6 0x244819907120fa420477a8331122522fe0f681fb117d244e12c88fa920b0a3c1458fc2917f0e941da80d3005a4b841448095011e006c0498233117e24f4482833f280e244c4ac493d8e021acc47d897f130624f42a782251f43492498849058512006c0168233011e024c81e890501363edc7d083311f79560eabd8a28ab03035406880950122160429d509f911a3ebe3e393109f53023c048828f05163ea245fc289003600b411980d325c2023c04988c5117e23041128fa5207a0cfc4accfaf051a42d2489c959044a08ac489495991ea089c4ac4905920a08944a549e9812a024c33689e8a07b42ac81e8331213d55ee04a80910ab255eaabfc4cb2afb0c9c836c7cf10613e96047809301223e94835828d20d955ee259853caaf3006c0168232aaef0344015814a8c1318243585575910221842ea5573945a0dec4bc5571858655be06980c7062551d62379474aadb006c0168238aad7557c36f49e9a80e27a2ab4c70110e9559e320891aaac31b24ab055658fb61f4a93ed27d1161558eaaf8334aa9f1f3caa75561866a1b84aafc745112d260e04a80930cda260aaaec31b2519556e2b38524aab300ec03d93411121260ea038982aaaf1b2418e832726160cd2aaac6c9063a0dcc94b555390f222c2aa8d4c90991553e44b86deaa9b01640574b4196b62d2c1ee8b40aa97086410d86b0aa93022c1659314aa8f082c12555458b02032c250537788de0f142029377088d550e08284a0aa8304041da830aaa7f11cc1e28601080954f608792eaaa7702342388856aa730994883553785b2072c402553583ae0d540c855338d961c82a98c10103a2038aa97c3b5061954b6080952b83a6038aa94c48b081d549e16f830eaa4b11f424f552385be0a8ca90c20d050d4b4e89e916503a24b4aa8fc6390c663652455c8ab1115547694c8524aa3711343335519820603d47cb551780765456228809e82fb0704087817caa274d6424a551190aa227aa87c59d09394f5602593d4aa1b024c17480e28edb10bc262876d00f5542e084810f1f051db63b6812ca5d70194975550980be541e2f38238aa0b017c01b550384060a3c99d55018596080c1458270a9ff11dc2fb8400a9fb0384067824b003e48baa7dc1d50232052a1fcc48307f1528e0eb8355294549ce1aa9272862b0dc41368358856f0adc07b80ae861b0c54066830ca9f349dc3f754f786f647f490587c8a9eb31aca79cb1b0c823182a78d2090e3d53be28d86faa9db13e42b494e9105621442c554eb8b66175aa74c4a909f2132aa72c4a929c9539e42a88b4a9cb13e439184cb29c720b445854e18e521c6aa6fc55d09b953760898190a9b70ba41c754d989661372a6bc515298553562468686a9a70ce437b43f987a210421f7c3ef00420fe2a68c059299f0f2c1f854cd8de61a942f654cb86321f3c19254c9905e227aa63c567298b150c2c554c38ab212cc26f54c1905621742ea8697099152fe2a883e108c114ae2b8852aa97b12cc27154bb86ea0d12a5cc31906ee0cd2a5bc6ab0bda17ac02f83cd07e152d613f925ea967158c29c54b18b72197aa57c37106b552ae2ad94aaa95b20ac2b488510b1152ae0c48538a953159c29354a7905e225437054a58d861b82a51c2e90719528644686e0a93f16f42dd8036a90b153ca42549d896614daa4dc6a50be152661b2871aa9031514a4041f3a64a0e5a0f2c1f303ca038aa4bc13509bd525609481a6a92713f4a43549184fe1982a47c7090d121b82a46d31f0db9522e13f8358a9130c6c1a35487a63e1b82a42c089010e0692a41c88f0dc152062558528a61f0ba41aa930ea8ff019c40492f7258e20140068244a8fb02342398856a8f7023c07a80e2a8f30074119547780b24b7a81cc05b047140de81b81c128ed40de81c90370392424281cc1c70386072c81c542582065092a3bc1c50386416aa3ac3c5084a51ce200938100f92a9e0e98103154d51c603284ef114e49540a3546f8d7a08e2a36c5bf0cbd51ae020841908024e0403d5469803a4b7aa33c1d502320642a32c5f70cf5518e07e946180a648baa2fc1c706620502a2ec5e707e5516e08981cd03560642a2cc0eb008e116405054078ce2501aa2bc0e1093d4bce1698207067e0cc49795455820a0c3a9d3c5c7274d514e28f857aa8a311fc2c051e3a3c611ac23a91c6a3c7478c23491ca8c3700cc08a81170822186c30f86b0a89f158438d43d587aa0f4c35852d781160b5496b47ab81160b5419f87aaa89b4b34122544b8b52126a0dbc055036d512617183a32871166e0dd859b07670eec1d9871a8b3706e42cd934f0625511e23e8410a88b0adc05752f3a5e609d2a21c2e302020ea418554418956148aa1fd269047150f60e88386a877080497892cd048550e60828312a86f0404a11543580da076c07143af875e1c6aa19c03b0856116403d9431a682027aa17c827093150b62dc85eaa8570b94187539380da4e4aa14c3a905c64cb2a13c2d7100950962ce81fca8470ea4189542183be0e1aa0fc33f05aa1df43d4941f002209d2a0fc33f038605f2a0ec3a328370b8c1894385870a038aa0cc2e303be4e22815c1df2055505e34394158b7e1992a09c3c107fd5046088814aa81f1544384540d891a4f62a05c51f244d40ae178902aa813122420754078b721992a02c5bf0c55) (q (ReplayFast.packedGroup 6 0x5012464c0d701b61604ad2851909ee24ac36086d7142223241fe8a3313fe152c2c48851105607b4a7488e70252256a464c51909ee26fc4e4854b0b12214441581ed29d2232409489429423035c06d858100de286c5048a1113e2152c2c4884f24121c7c30085f7225d56960389180ab470ddc43f95a1872a567e3fa88b6ab3b094c79e559b8ac20fc2accc0d901920c4aacbc55b0e35400e8018ecd04ba3fdaacad06d2625562e12c8255216525ae4b3897b12e2562c4b5559380e201bcac8c5b70c55563e038806b1e86096489e558d8032009c11c558b8a9612a495385891066213aac4d18b2b0f036c06484a28e631cc41225585a52a0e5aac1c36506b555fe1e0841507fd2b5e56b850115c555ce100956d85b60912a88c56109b9539624993bfa77e2082a67c021005200bc01a91fb09c151363fe8814a82b493c20853998916104298ec6830b7e189292dc3cb0899422e085819d02fd420616880e9100941fe10b92e0a06b14840c0438183960b741c050338382043c0a34fd980ca072498a4fbb8192031c1e5805d006d3eae29985ac9f430b4c123411d823a052a525c0f3245d1ece13887b30fd219ea489c9130cf529063638a398d9232da518c06f049600b40714a2d911a21742ea483f907e0692514c3630e3527d633589f4943f1cac92d4a0f89be139425a83f2941b25fc19349fd8d320ca24fcc68d0d1e55fa4fac3dd0c7e17524f4c1d12a19277636186dc93b3152ca7249cd8bda17ac02f94ce938b16e413c86609387150c2b38522934700749cc49838cda089c17d82a092eb0ddc1cb494b8a2e530a4a3c059016524ce04a809328290a4e49989a3052622fc4a5894692df1ae47d049559e3243ec20c90fc92970da44c5891b149608fc4a588ef0c9e24aa4a5c08f012619d416182c512be0bd410f931d2621251e04a8093128e501c32649479266034c01692e1117e262c48d8a4b047e441a499c9331236292c49cc63d13a124ce49c86d7126524e631888bf125624ce52a891b0c8a2742496c6d712571ca437a4927824a0ca2491c7290a321bda462d44d00f90a4e4d188bf118a1cac14988e111df0354069809501261a9436b907c91c3146c37b429385262952462c293118a295246dc2270bb523160f688ef118a22fc491957b11c2236a491c8c511b6231449148e181aa03440488a070af62382491c8bf011e00bc00d892d13ea27144ee809b07b60fc47e448ef918a0354063808f005e006c2b189232af623bc4968a0d11b627d41f8849d13ba271404d83db09223f62491c8c5140e28342b38a1e91df0254048855b0a7523160f6898b117e035406980d1012223142bd83911246422c8b5837b2ae605e44774923924628842b48a2c924715942b88a4091c305e484548d581a6233601692e0918b22fc04a80912af62344466853d094e24e439486f701aa031c04a808f005e006c049849d07e2231446a89f913b2270c04d84911fb20f744ba48c593d21c04470854b1189238627b88e1139a154c35b870113d227941ed9550919b22fc39488d10dee13dcabd898b0daa0c7438087150a8223344fc89e50d6e12a44b748cd8a8222fc39488d10dee13dcabd898b0e02233449589270d6e12a4499889f105e13241ed8922919b1c5446886d5063a025404988cd128e1aac33248c58d6e532446248cd93d21504abd870113b21adc44f882f119a53a24a3c091012a14fc2b189e90a8222fc39486f72af61c04049894712961ad44ba494b89ee227c42a85890922270a4a3c9e90a821aec015802d0d6e12a490e85b111d70c8c35848d181aa034404a80910d4e160429f48cd91a204a44a548c5895213e4a7484c9118a04a446883db119923164a583db128d2306a88858a8527262cabb88bf12722304462895511d6560c35980d3011e024c01680910a9205e418e870120fe3eac81a82930e121f841a1833125c241ca4aac9391182231447586b30e02025404981fb13f2154ca038a310cda1c243e789fd12a925be04a8093280e199451885b107c21a7634e88e5905e132246ec551290d23160fa8a38918307b449c896f118a55ec359870111ba150c4c187090f9e3ea447288c113fb08ac9884983812a024c336940711c923160f688c492eb501c4fe48c5917e231436486b30e02023c04988d50a96141c46086e1111a1f1c43a931105320a447dd48c583da23124b7c9390d661c042a79033141e260c4b7889d2af64a0c4bc8179267e25d2507d0330a9e24e43598701141e19b443a888d145247f428089f4945324e4359854f0e02283c3368875111a1c243f0831d2af628a41a1817923fa14045034a29aaf642040bc8a28a10355ec514837b1272153c3598701141e19b444e9283267e287a83ec6870ccd283e364854f0d661c0404a809313d221d444686e10a02501c50749e98cde27a2819c54f12721acc38085071f5240cc36486e1111a21d43368a46a07b19dc39050338a0e153c359898310ea223437086c712e93ea604a8093280d22fe45f8fa9127124ce04a809312653f0e1938fb78f9e225c37049338cd6501c4994fa9876a0da47d2c08f01260b0c15e86752ad93bd62eb897f90c21f2a49ec319064d22fe45f89a29227212c98a438b8d660dec1c548bfaaee0ce452a8289076a0e940b588bf12263ea4abc8fa49227034c01692e10126) (ReplayFast.packedGroup 6 0x10ac3168fe72bba01c476c901a9fcf2854215900701b60324038849f2b4d3b5614a80a0942b01c4803862d22e23b540b49014920716dc2f5462d883218b48038ed5142a01b482581691fcd0ede4819599075f0edc1d75007a00e577e0b78ed4abbb05a476a55db8e861b8aaecc0d7004a06641b38192abaf1f3c1955007a00e3b54804c0db01924d6a803ced500e201acad484d91d9e401c20f9008abab57547a1842f22e1575621184151e81574e36386e0a04b1b7c9578326a03b03b412c82cd10ae4bac3a4800500f1242627489089daf10842168f589dab574c76c80711daa3b5c80e843520353b5e211841f20493b56038806b1dae3b52ae9c1612b9f3b648bcc07122f2573c21195d1883e4622ae7d17f2b9b10d48be55c180e201acadc88a32b82106c7bb4a1589de2852ae5d5cb236210e48da55cb885e10c48ed55c98832109421191c0ab73108cadc55c389de2822ae0c07100d6228c7bd55b9883e10948f34ec7840e08f2316cec70c5a56e4ae195c0ab8f08b42e483f2ab8b0b4ca8155c39db2570a750d01f1d41570e211841f02c24622ae0cec70c5a56e40388ed92b8210d40b0917cab8301c40b0917e8f2f0b4c3cb55bf84aa50eaadec2f504b226d2adcc62d1d8e3b64adc55bb871e3d4aadcc16122f14f5e4559316a2f301c40358f431e8e106c7a2503b9ede10547b1502f8f360912814c3871e9d4086aa7893ca03f00a400c86bf0d7a0fd2316c62d1d8e01ac80f90210b2a05a47a450219d8e18b480f9021205205a428b841300d656a47a050299d8e407c0359028a05b3dc422a8ec2a05305a47a25021a03e3b1c038806b02d23d0a80fc62d1d8e407c20c842b07b201c48148595204140a603881692b4d407e3168ec700e2407c2ca81690a2e56a452791749f6f3edc989502182d2460280fc5172b5205a48bc4a3584aa4322316c62d1469405e34783269fe722343e3893c930b01c4037911f130a44727f8d0d7086a435276dcedb086a10dc8ed4edba3a210e48ea4ec78c5a01c4037806b005200647638ffb1daa3b6c80d903b086e40847f983f30bce56e47f84ff39d8e01c40358ed51db6406c21a901d0b32407a76dc0711d8e407c2ce95869d8f036c0648ec7083e10942118edb205a40a49eb902e9db73b1c3168edb2b0e3fca7fec25912193fce20c841f202e3ff4ac68ff29ffb01bc7fe95b984aa243276dcec70846107c76d859d0b32409276dd0271db3036c064849e9daf3b6420d8ed69d8f01ac76d806d1d8e3b3c316816f1db2106c2758ed70b3a2822ad4c02900320fc2a78c7430db918b606d80c900d616144f6862d29e2128c76b54f18b0a2324a7895a8ab6f1f2c3d28268ab63105c7ae55a993da18b406d80c900d656a42518f44ab5305a4316806b01b603244f684a31ee556762db85ec9e4f567479350398caa194c2db85f09207036406486550cea0c3a316c62d120605a4ad44903920618c44f695b1084640e4371889510aa163aadac5b30ba956ce16c936691ef23dc1225039ab62108c20c89030c5a27b446480db019201bc01384a3224a46e481c90db04aa247281cc5e7207156c646494f113da036c06480712b65240e31695a913da036c0648071120656c421c81692b67128c8e855b1919253c4038816923b5240e21184250c5a56a44f680db019205a425191e68c5b27b406d80c9120618b421284a3205156be3e3832a8c5b27b406d80c900e256ba314c62d0d4a18a2481c9ed01b6032403889032b5f128c80d490393da10642119587202e240c4648654920701bc7fe86311192179c7f98255123a240c371854d24e156a64f680db019256a42519008ab53058c4f680db019256a446494f0ab5756ac21c95ad8846460aad5d17f084a464aad4c4a32311569e8be95a5883245d29d9c02900324ecaac6c5e72b19562645c8856aa7b1b0c38f54f18a1613fc50c5473838254f2a35c88d27e31f1c19251f184524c4245ec8bd25d547a65278f42a26301c40358f43083a3d2a897c82b10a244862a5858aa1e300540039472a14b27b451a5069808201ec1f387fb0e9523264648a35139e27b624889ec91b719b446d506789524a9a81dc0712076107c2159014a07701c40358ed508263b4a778c5432591293e20f842b22e128ce33a871a94374bc43a4824110ad284625484c893ff0c649f849c989d640ea4dfc3c128d526d6038806f00d63c7c4d3d0a504be43c24c2c07100de01ac20d84351e3d23264a188c892d7094c12a8f38929f25fc1924917a59e0c0247bc0d700e201b483291d1066218048d3933323d123264b583391192245c037912b00da41a48f28a15129e036406b898511ee0cc41c791aa930b0964a1c915e922f01b448b958720cd25c63fd83e4922f25ac19c8071142a13ac8e988c9129e245c03780712242036412c943922a9253e038806d00d63de477884eb1ed90cbe4848971129e096412a8331065e4fc24b5c8c912864644038918100da414c4adc4eb1429250e06d80d70b01239e473912f224217dc89848e791ce47742fc91de91cf17ec30091f09193232406b80db0b021bc4ac448c982de2322427d4f1109d232628c84f711ce23244b589849193239c06b80db0b02146427b80d92b4a23241c7916b1286256c36983fd1421256e4ea8377134d250e4da8377149d239e038806f0dae)))) (q (q (ReplayFast.packedGroup 6 0x1840558425083e00f4211810914121b8c44a88550b1e16441cc854b0a9e500c3b9406180c2256c0554061815a02ac316806b035e3dcc20984691ebe0ec42d182bb00c2071c0dc8f5280c30424035806102821cec3b9808700064b2c4f88ec4857701ac06c80f1057506e603580ab035e3dcc056862d021211a40dc80d901ae0e3a2d1c06b015606bc7b980ad0c5a042423481b900de3c9406c80d7066256ea1d8c06f00d63c9406c82cd057748b479c41b980de01ac7928061076a0e9479c8f53059a03c419881c7117506be055862d01b60324251810901ae03240358025003216142ce8f79039211d427783990ef607bc42688d70ae6147c0c98efd033a4b7c76240ad80d602b4316806d1dca04241d891791e8a02ac23484131e8206bc0e484ef05763cbc0dc8773259644c472a802900320fc41f984bf09ae178c2f383b31e0a0124096819b0a2e48f215dc06b00da3b940378f19059a03c445e41af815a01ac05583b11e8a10748bc8f490b3227b44bd88c9147601ac0368ee500de3c6419881ae837302b403580ab07623d1420e91790c5a01b4772810900de3c64a2f83991e9216644f688c9147606be9eb8a3c815b06bc07680e70156107c056913f05763f02056c0db0192127c055841f035e039c7e780d9019200640568312835f02ac212841f00e201bc0d78ed92b4e44048c692f12b1a43220d7c0ab084a107c06d80c900e206bcad5935b231906be3a487710e9602ac20f862d00de01b40dc83b122f2413c880810928be459c0d785990732462a0d7c62d0156107c036904f021245e480f92cb007a035c014802500320fc41f989f1097e135c2f18fcf025a56a40cd923d21120eb40d743b181b603249ad95ce873307242778142837302ac20f8419084645dc8ba85a90156106420f958722e902ae06d80c900e206e41d889090156293c1cc40ab921206e403883b101b603240559183086e0e669ad917c835f28a40c840ab921201c41d881b900de43f400c8027201245f407780ab0e924bc4a8390c681570ec40dc862d00da01c48268109121240248be80ef073216648c081c908d626141b885ab0b463a5c06480190efa26c489e92d307520cf480a871b035e0d9c1b29087015605f40ce8fca936301c403790fd00c209641669588873306e41d880710c5a01b48268909201245f4077806f21fa01841cc9181039211ac4d8913d136a0b3497e95890e9126c61d881b90c5a01b4038904d02122424804917d01de0e648c081c908d6261406c80c9284526160368071209a01bc87e806122ca0b6419888bb91761cea1ccc3b100e201b48268909201245f431884f700de43f42b188c913da28ec4c28399066225ea1ccc071227a45941d489b107324c943714985837201c41d88909201245f44f6806f1ffa43f2484c62d00da0ec4035812502e50ec60dc80db019201c4036802900323bac7f3816f130a454c8238435087245448ab849d07e616742f39155076224224c2c16f1fce18b40dc803d20be04247f882bb130a4bf43a592cb13e30324014801925be0fc40cd89f09fe3417c076812501b60324038806f00c23fc476d93dd239210e489191cd059a4bf43a4950f236a47728e4c0ed01b60324038806f00c2447c8e482cd25fa1d24a8791b523b14f760148019277342949124ff1807a01c476c898504b24bf43a587952b1a3fc49dc8fdd086a3f7a9dcc2010052006414a95c6a36b0724a9d505f80e201b483084351db2417a15dc0db05753f9e0dc80711db205bc7f3501ba03610ac21891d4a03746bc21b91b4a02b0364064802900320c4433a83f29fcf3f9c21a842f235d3f9e8d8842b23a13bae1da95989d3f071cad94a0f88623a7a4f8c4bf025926d6038806f2b1e43f21d8d5bd00e226d4156c255217106e6038806b0c5a3d0c156807100d606e40b78f6a837301ac0388029003206e425f84c507e23d620dcc06b00e2049406b8025076227c475f81b91df206b40c941b980d601c409283b113e23afc064801925be01ac038806d1dd604240e081430ee64b2c3bf89f11d7e036c0cd812d02fe012c0248f591e16496c7b385211eda03249af806b00e2396406d80d7037606e438d859f0af527c6035807100da3bac08489f11df207049ee95a893e3010c035807100da3bac084806f1e3e036406b8025032606640cd812d0ed61dbc3b8875928be050c7a780b706aa02747968289051a550479a43b189ee530c4f842ad8c5a01ac038806d1dd63d0c092802900323f9c80a8f6920363dac43e84e909f6109c7b68f590b3e283c1d88f4f055a3be4aec90a5a9860fc2156c06b00e201b4775810900de3c7ca2f87732596429497482d901920064ad48ebf277202ac1568f0b05123cb4100826eab53010c0ce812ca14b01ac038806d1dd604240cd81b9025a010c75f43b1876201ac03880d901ae06bc77c838700d601c40368eeb0212032400c833d06ca02bc75f8043033a05f4825c12d069b1dbc3c041af81ae00940d7834d0321283e825807100d6396409280190e3656a42f18a0ea09700a400c855d07e1406e035807102de3d0a80acfe700d601c40368eeb0b3a16a47b684e91ed53f9e06d80c909463f9a803c6ab09c53f9e0358071214a3da2316c62d200e01c403595df1e863d042098ed91e893bb620e95b0942b3b64776462d942a) (ReplayFast.packedGroup 6 0xafa4fcc9f922a1514e1bb9452ab774abc36e5403825227e4a0155b98976063c29c55b18c661b7aad5c7cd0f9e20bc3848693099944c689884ccab531ae4a43512f8ad244bc44855a78ad22302acdc1cd03a20d72ac7d25f06b2075c0c9558da496175aa35c31928d556269898327063231e2a01d4030dc1561e04a91fb09ba137c1e58133006d55b631f8c2caabb1b342b892c8aa8b539c2c4554181be0e3a6ffc5691bfd520e3619482aa6f0da497e529d8d661ad4631503986e64a724e9c01913a517ce81c85f2a10f1b1c843438d83ae0e32a98c125064d543e18c8328aa0f1aec393871a87370bd41cd54f78d9e0ddc39054e983c2038aa72c68b0db9538694793f8a9931c0435c955ca963133441788628437086c10685eca4f349e445854a989fa14246c15471a5221c82a32c4fd189d517e1ec85ea83ab075408c8192a2a31b8444687c710564542265d06d09955176a3586e2a8a71d0449e523d8dfa48f280bc8750f26223493b90170dbd511632585b7284950ee0948aec9207192c4815433a9921332a12c6d70c49508e3e283249ba7159c2b48dd29adb14042858d6ca80756bc44652818956270c3619280914704a49dd487d914621f2942c4ab29024a1426453f58ae2381a9eed4c111194eee49e94f907351d7e078875ea76749dc4215399804208e2940d2810dbd4e2e28384cea63f0c2416352fd8d76538296bc8ab0dc1340e1ba8d02a5a720dc27951218e46539c89052b9a4ae18ba197c4f902520cbc4484ff39fe647f295bc8310f9e24f294ec1f323f94a6e11885f0a4f3223c98b525995e204a46fb4c458d661adc622523f839a038a91ec875111a4c5a91ac6fd10ea22344ee51dd85be0c4a8e6c88d0db9472693c832aa36b04a4267906d06553616282850709f236128bcc37b13b145561068238a2a3132c898c69b064d43c637e86c3290d431e98f86e2a15b1b0c3648c08a10f1404a43508381de5392840c6cf29ed41ae02f945ca0bf070c96b47ab83861eaa4acc701257102b631980ac920b24144ac5047810e420281ac0672a6d407e23f9544a02b0724a384ffd88ee519230dc48b0c353fc6236929a9fcf03bc92c4fcb8dfa48d24bdc48f12f515ee339857a9dab042cad44045808a3b52776c4251dd93e86ae495ca9dfb071481a4eeb81d64fd2772c1052a493b6e17195308a5712c42954ed98a8652a2750c0eb286509be16a826e915b11bc45648a985ae22a2453c069114d229601d88a49d2f1bec2bc4e778a8648fa51dc559147539ae10a824c9177119c45d45a183b216820dcc1d90371399e172922c938b19cc4e249238672248a560c37710fd292e0ef93329123152ca7447bd83a650923ddc0f928891ed607388908a4f19c4a5841af85d206ba0d2c04d149502ce4ae86b90cd20234043808b0ce619c449b8a4504560a7c3de87bb016639ac38440b38f7619c4522895d010e0234334808b0ce624dc115829f0f6a4c0c53789a1250602245609083215a069402b85630166149c0c48a2695831eec3388a4512ba021c0468669011619cc49b822b053e1ed49818a6f13421ef435c8285253a39dc38447bb8ce229144ae80870cd2022c339893704560a7c3de86b90cb21eec73387088f7719643388a4512ba021c0468669011619cc49b822b053e1ed49818a6f13424a0c38b8089034a158c2938a270a6641ac934929c834b021c334808b126e0a7c3dd87b5260629bc4d0878f0f7a1ae40d28ac1144e1bfc38441a58112021c0d288e89cab18043984ac18e2e1c54547c18914fb14e4357835e94df0224045948894bb0bac0714a3d84560a7a51dc18911ed28a628a86f694331b3438f4a158c6e089c33694ea94130b8412749f1841609324f6c5b90ce217b24ddc0ed0e6343c439849b5840e3e824d8c05b027526b62a285530aa22b024d3c55d09bd25ee20f901a914725ec451498581fa0c4a43ec97b1eee21f47bd497bab723b6a4adc3e107be2cfa2d1c03b0b45247610082d90485243607993ba9213083411b48f7896614e246bc0eb08da1cfa464c5c3006d22f636192b70e3d22ee1e1844f088521661c8838f109b0d8c1af462d8c224e622d1c0e727150ab64d382590559168624285330afd163e2c785a114ea08a453e45a1844a089c547458f94ba29bc1158a5e8af709fc15f44f18cd61752056c6c50b6628b436f40ab8c0255b200cc0ad003202ac03684f10846107c76c906489e301b40358eef083628521dbc4131ee90ec60d692de8697151425584c8865f20ac428859085771c7c90586e085531654a2941b98a66064a06dc5a101b506be1a582a881b7169c38d4019803202b60b780ac80c312f435840198c5a02ac03780610846106420f80191db2570489291b903f656648ac80ed25fa0964166874925b6563486d943b040223da00cc0610156107c21180ad00de036c00c84ef14320ce44d6832f2b0e449200cc0ab01b606bc030842308323a84316841f021202b403788c90b1e21643fa95872b8244948dc81b9137600641db915925fa1d243b8945f072d06e60379125076a456412c891c8033035c06480290032566c0fe41af9476570c46440db81b6032425180ab00c2107c2118419237201bc89295c1084a18b409280db01ae06bc27784f123ca1b742bd8895298621549d990db04aa163c48641af8c5a)) (q (ReplayFast.packedGroup 6 0xa41e5838306ba05d40c180e3060e0b0c0da81b12a6e138c7108e2d2bfe14a442288b51c9a32e4b0d871e870b533c13f85b90ce6199433084872d865b3c357836d012a110435e844d00520f2c2f5838306ba060c0718307058606d40d884e304fe0db433996c307060d740c180e30d0a597431886dd111a21040ba96d10cee556c1c28529290212c46ea8ed91bb90e16b2e86dd111a210470f96952cb622f21c1c3830709250eb61836d0312156c53e835d128640aaa67d4cf0d7a4804b68c6730abe287ab67c09506da497c1ac818303120e0c071802908995b0e1b680a706120b0aa67c4f70b7219cc13f86610cca121c1b686bd0ac21c6cb61836d24be0d640c483ab058611340d8925b299d5b366278503185934e63208b089a4334842818d38ad9730b427d8c4ead9315c46275633845658cab63c1890a79168e14a85a2ad8b0334065838ead871abca4b56c18c7e19045a256bf85c60e3ab5ecde10a8e3692a8ec641167552b6a56889c99731b343678cb89bc7204c40f4db78d9a15c4258951d0e3d369e6db85450a8e369a6dbcde30aa236dab5dc3dd0c86236ab5cc7cd105e2842affc4ab2bfd5ade2b084dea10f1acc843494f929e175a464c5c111915ad62a284ab2d6715c4958c88d1116210490492b10a494b5e36192d6a9071c8ca4188b0979f14042838bcead6319045c056af86321b3c43c56ada656124ab55c0f10929528636494a0ad5341b426656a7a95a1f12b52c3e107be35a2b51c3e107be3592b50c0c5109215cab4fc6cd096215c4a8e87c8ad3b2d3c2a38b68abd708acaf556998ac25a62b4dc5651c2d5a6649186a72d1d57aeaf58b94ad2f1a3443d484f909e162ab4ace2f267e385ab49cac125234a44ae756918d9a1b3c601568f826a146426f568d86ee301ab45c6cb25915a2617d8b44ad0f53e41935685847e180a160c07105815a0e419889cad030bbc83f567f8bd6017c119567d8dc2482c390567ba41240f2878c6b321e159e69658802a95b4a0c292526d8a0a52b493656778d520ce449556758a0a13e46c15673ac6a2efab38c059037959be0b786f2acdb315c29e566b83a2536ab34d64f29b70d7ca6d835aaccf21d44578724a9e31b1ca78926caccb0f6c93656638aa236f2b30c54d1b4957be18c928c8bdf16dc2f754938d8e524aaadd5ef2ab5529e28483db294e0d2a938d2710dc14ed69da81bcacbf007c01a83f0aab7556c2a685431b41556e6d185471bbd523e34695509ae3357c2a68d70a90f523c3e783250d2a1a3ca43538b8956556a942c3190d920cca6c8cd911a75480e17d83949b23142c6904d85895255426bcc0910046594a6b6cd911b0a35b46bc4e0b8a964e2a6f5c5452509376eb2783589b23376c9018d909bb737546f585031ae11e7e16c833101da1e7a6c8cd9109f6382a6bccddb09fe35e2b2ec6c32c29596e2b485671c0559660f5954d0379595e2808c2498af12142c04c499892315c2b28c50989315a42b38c48acab2c6c31d8c66a18f1acc863565386b60d74049964eaca30244049835c939f00644e7564f863e0c8401b564d8122023c0de55bf85b256fab25d2cb0ec14a3635c928ca91f225ca4756498d8e1b24659562f8ac258bab23c21f2a1d59162488d8aac8712445df46f98c961be2a98c4a70d3654c2b20c317064958fe35384d10de55686ad08720ac7b08941924a198ae22862b1dc62b0c4e58e62459256aa6354c427152ff843e4bfab1bc211046558be28c962eac6b0894ae755a98d9256a2afbc6ff2bed26fe23a89bea25f13e48975633a62e4fc690d888d0d324fc24a7c68f129d58c68dd91d308323dd2b17c13509c958b628c94c2ac571ae43c6879124ee1c2434a8326ac53153c0d156278cda587a6ffc5671bfd58961bb8722ac4708ac1148b049c4338842a385431b7d3886710854d1b6d27f693b89fcac4304d4271561f8456581ab0ec22b04522c2ab0dc5710ace382a6e0cc330a8e314a6dccdc10a8615346dc4e238d66521a6e0cdc10a8e388ab0cc4910b11585e88082591e89585636286c71c255236359948cac271ab41ac5219a4321b72b08c3cb2c1f01741f9560d8a063812b05c22516dd582627b960912792b8e571854d0a9e2b12b04c125298529b62aa8a6c95c736ec2aa8ae2951b58246198555151958262a6854f151152be2ac84b300be016c27152b1a56205d4a5756078d72532ab02c3772441580e93889dcac030ddc4ff55ff8962376a472c66d10e9218e472886295f708ac1148afaa43b4b8431745cd8b9a4872afec66b07c25542afdc50507be1322afcc56721b957de2559550a9430c6444194a0abeb0f84a6055f38ae23812af8c5450a96314aaf7c5450aa2152c6d94fd381363f4aaf6c69f0d4218925adc22516b555f6abe84ceabd708a458655e9803e4c8aaf3c5690e3d132e27d84a909951ce618c86d30e714ab61b892acabcb25fc19552b7a56e2242af1c4a92bc3132c49e51218ad24482aefc5350d61554635b9550abbb08aca35d46b23f9576604b81a8ab631b14ad855d78456573e18c8324951f156c1b38a8eab97575c38455c986c64bf2ae3c4fd0a0e3812a65d4cb0e11570e28395c1825227e2567d5c12b862af42a68aceab87153c2aa8da2ab8315442a58553158534be02b92de956334bc2aa8ab0ab7b0ddc9bc515185ea) (q (ReplayFast.packedGroup 6 0x49b2b7bc6a70d52048a6bcc36701a2034c1c78d78adeb16ec1f585eaabef1514afb4d719ae2152c2a88d64aac7593cab156f38a9a421ab78c4b3096e0662b26c561026a5932ab1d1fb2ac600dab77c5bd045e17b2b6ac1cd03313576b6a8d5cadc343e412a8f3ea60f15a4983547186ea51c498851c382ea5bba690cd2109fa14246915199826a252a89ac701182144ce37f87011a1142c61f584b509c51a3e34787c8a1571c748624fbda3864662482c90522663ef414a90aa9f8b0254b704fbf83be0d6a7d9cfb3226a3f1414790be9f673ecc14582951f7d3ece7d9828d21615bbe13694ba9fcb437c7f2829522bd2e5e1bb8375172d5bb61ba8342a38746fc38e91c293a7061c4e956eb85be0b9433056e9819a0a1a948c5b925215b9e89c8fc7052a4312948c5ed25225b9602f85ea9dd7011c77556e38d5a083cb3f5479806251e2b70c3cb006d48d63599234adbf04240a143d787ae1132b6ec51709c958862b09620836316e40d856db86e25b663a08324adaf3d1c8a082592205311635c8c44a9731b3ca5c547389de51cab6acd1d06e63362b69c375072d5b3e2258526ad2b105c7b5558ba2d2464438e9194a617573c98594b8aac734ac099818502b2048aa74c66f16a932463619563294931fe63f8c9098df0dd46374b3d807a01ea59bc66f05412c8e5978b3706e62cf2590d4e916422c8a6c8cd911e0a562c851567d85f60a6ab0ac22504cd57fe20e84371e854a462dc8665268a17b26c8cd91252106c60d88660ab2745247ab8259222553a61bb837b16615176177824aa03b1b0cb3e42bb8d860aea6eac067203933a62a68dd4992333a41bd8c909bab12442c84dd39ba637529e6d103219609547a3533186ea1f2499883449b23097c1298f189a9b3d2c69fd14504b2441a695c56123f600dc09984de837b06f40f081988a0b36446958d3f0a0a35326c8cd910a12141c69253b386ea0d026eacdd50ae2377a948d0ed2b163cba66fc323079d321e66f837b190d31fe1bb837518fd1c961ba834126621c92940cd9f0922373a907c7d51161369e2af95069973045408b86b099031b0c65c4c7583d653a24b3c96721da09747974a7da6220dd4a704991a13e4c5a442d29129ed0e1611f926e836319cc2dc81b10bda08bc2f5805f0cca0f2c4428487012a0db435e89430ab6264438d872d14fa0e12639ccd706e6346a53ec55b0b721af436b86852b261ac401b8115023e06f429c81d328f50e1644286730b7219940d885eb0bda017c11789430ab60f2c4c88487012a1a1c06c80dd006e061c1c2494387961b96243844c836319cc4a188850b7219cc33284870bce06c4481860f00521af4339836d0e5a1c6c2dc86650ab61134019822f07ae23aa0d8c5b90ce619942438687046208bc44285b90ce6199424380950cee036406e82e50362156c2258037030e12ec1c2c5810a7106c61b68673058616e433284410052113401983d703610ae69d99310836308bc31886bd06461ac436081b10dca06ec15c41b1843e1cb415c8561036229f466a83852b9d29f636f888d0f8e4c44ae78c7718ea32049408c72836306c463548858ce622144a149d58a8e55724e9c4bb0a7126fe36f93172c29250e1b682c5057e029c9c3488580521af4339836d0abe1c6ca8385b90cca121c04a822f046222142f583cb089a26444a1868503cb273c0f24991890e025435384bb006e0364ac9868692cf096c1328f1891bb1acc27e88dc910b121c04a85b9110a112c4df86a7097600dc037807101b2006434389d313aa259c4c8837b241d26fe2258487012a16e435e89430d0a183c3588323004a07924a1c55f090e025434380d9006e061c2cf8538910b121c2dc86bd089a00cc1eb83230d62183c36c43858f8a1f3c90488970dbe335472694f71ab106c66078c6d0716301a014c36d0b7219cc13f8661036200a40c4855b14fa292c1ae41b59872124461640299b4e16e4339827f0cc21994243844d079600a444285ad036202544a18561070a240c28e81b4870b0db434393d9019a0e141ae41b58ac20db419d8e2d1c9a06d416182e5130a48ac18985f5019603942bf89be836b15841b680a7036a0d748158d6d2c3646424a1cda703621af42dc867304fe19843328487089a0f2c1b6871b0e5a240c91593d912860b0a6d3c8850ce616e413f86650cc2121c22683cb0d7a0f5c1b6855f2a0e1c6c01480950b56157c33b84dd279a369c1ae81751c5a39346db8e14910b16e4339827f0cc219942438095089a00a4442945d05ca079260bcc1706ee300aa67c4b10a5149e693c953ca8bb09fc2dc86730cc21994243844d06da221401480950586250c9e6c2f103c9250e0d6835c910b19cc2dc827f0cca1984243844d079617c40d886db067617ac10f80290b5a11041b68943019a029c161898506da039406580cd0db618c433b86bd0e5a5b14343857f29320d641ae85f50ac20c5c0ba89bf09ee22149e6945d18d94f364ee88bd0ace223442094811bd1221665f8d451c5e0ddc44249bf9ada45fc8bb9191137e3d1a4a1c1b10b7219cc13f86610cca121c04a86db06da1af43969499070a4f341ae438586da060c0da80e305ca0b0a0d8c5b90ce609fc3308665012a1af4b6889430d7a5b4413f85b90ce6199433084872d865b3c357836d012a110433b8385089a) (ReplayFast.packedGroup 6 0x284c512899d0ae2151c4b2c37b259124d606980d50d0d026606980d50d0e02620a9c33f131e25941bb89a48133034c016824b012a3c84237808f1d6a024477980931e2a01a406886311e5217dc52686630cce1c2c33986ad0de624d44f5885902a6026c04c905f1e35284e2fd8a1282a70244779810b021e3b2c0a98ee0a6fb1a9483ec0d501a60254049907c91ab295431886d711aa501297cc09301223c02795c09301220d941ae4f0186c60d72453c8a726fa3bf275bceb71e020a54795484dafa6213452a502981aa03442c1484d8c621b5c42686f50e1624ca796c3130579213636b85f501a6024c01680910c624b8431586ad1e5a213445f4f2d81a600b49708f1f003656dc0498f2d04ae40a497c8796a053024c796820701223be40478ebf01a6034414795c504de0cf481457d3afa6291c31b891aafa72454069801b005a092c78f82572b6f08e47854329ab6e0ca2be8c365054e0b8c1af81d701c55f3e383979f8c825e7ab29c037031e594abe6c5b9006609fc1909491280e497c243818f08994a6e33a83ed25355f2e13f83650af65f2616280f725bd5f1e2a78874af833974be08eacaf8b0bc433057c3890e4f62be0c41f1d495efe335894eaf7b1b24aa795ceaf7701eca17d42f0ea5588e58c8c59044e2e3a9f9c05f07eb4fcc1fa560bac46582c5f257b98d320c92bdbc6bd0d761952bdad3812e7d5e8633697a090b7216c2ea57b3859a0912bd8c1c72dbd5ebe2d99574af5b03bcb8941f38d9207cabd5c6411c195cee025973aaf5319ccbd3c5bf0cc15a161148990ac2b1b4cb42531ba6365852bd2c3190da608fcb1e860310ce1f128a8c37323f20e541369150af471afc1b6944eaf4308ac4a754c1a982473286acf0d084643529f2c01f27c95e7e114894eae4719d42f656ff891a5bfaaafc37b0d9218ec854955f262d43de246848528d93efe0ec8fbea15308fcb914db38abe156c6d94f27a1523c9c78950a9a152096412a90c2a15342a412f90f6af3b00d40168027003e0d9c6ed42ffaeee097c17f56338d8619b4b19579b8d7e156438d57998ace54f2bcbc5570abe064aa26c3c3088a51341f3579580ba137293dca11095249eabc9c37b063a0d02aefd5df06bd498614a80e924c15c0e08981170a71355e2b084e299cb024c1759702991b355c672837b1919395623b8e54af23039c03e578f8da608fcb8d569788fa103a950d1f906e64a8238fc56724124a0cb4b871eab3f567c4ba578d820616ba681c7270a2a1bca602cd431a06385a58ecc052f1a2dfa585cb79163a08ac5854c63844a089c6314c05af1e5e445bb4b85970a30141128ba0970b08a41138b84af2318cc5be578f8c761904720578d9c8a18dc724578b8c863912466c8cd01c55dde01f9776af1309940405787807e01eabc2c02f07e55e0e01d809caf03043c0a1577f8c8229c2bbec10f02fd0a0634282810cc1552eaa58286aef7121492d52cf8a3e064a17fd2cf05fd5de623d849eaeef097c03c577589d61432bb9c03b00f55dc606580df093d5db600e976caedf0c741a1575b80be00dc1f5975aaedb00cc1f952f39f1e3e047c18f8725e63e2266fc0350066337a961c08b05960a2c96147ff85960c123aec7ff0eb95dae33a85eaaed316dc32585ecaecf084c17392e0aecb003c00a823caec70b949b0922aaec311e42368588ae6f19c4b9b575f80ca019c19b4017866e5d5c0328016a7e30bbc127494fa7e21a2c4a753f1a7e21b7a4fcc1290aa627e248bc0ed122e01f2a62c56529891d0e3a195d28b9f12a435c86fd2942173ca35423b80be4e4411d575d88ce1252badc05f04755d663858902a9071404a41575786660cdc0e38142aaa7554c3e45755890a1132ba9cd0b06f6330a459c86d11655d462258536ae9f1acc2aa923cae9b017c7e24525a50e1492b8cc4fd2e32529269fc07312ce34fa985c6cf26155d2e290907293770b344dd527d8d9e49f443f5749839a06423b1c0630ec523c6049808f057a23c2ba3c6190af95d160e484e92dbd55fe23a957eae8711a4275957eae83024c17380e2ae7f11bc1e283feae7b04640dc476d807a1db21d0c3ad07421c6a9edc1c927b55cee1e08415098a0f9207fc0ff246f165491b573981f211ec96f802108995cde2dc866091ef156447b5735a2060cc48b4506da0da2242b99c6c71f6d5cc62df9490ae5f0624357835aae5319dcb94572d8a9a21d2b95c66104da5222b94c4410cbd525e2b09496a67f05e499f5727825224f2b92c31b06855c8e18e8332ae4312a4279571f883246f2925d24b09e15c76a7b920f24dd5c6e18e837306655c66446971790562842a45c3652915401e33a90070be15c56a48827f2c2552463399490ad8f156cb63568f8ac25a3a2bdc3650af50116074804493a7156c4e956ef8cea5bba899c6fd226553662ac94d8a53b1ae494e4a1b80ce286a39dc0650e75166e07c859aa7970b4c9e557138856010403d571180a24a8a472c6b511c95c3e2c494e70f915c36184830701c55c2e2a38792ae13069415e570782524c4ab32c5512cc95c1602e83f0ae07040c98457018a2e269a0f9c1f30dbd5bfe172952cad0f5a1cb69458b8a9e162a455c8ab13b95bf62b3887ea63f0a8c1d1835c814f029c98f56fbadd60c3ab7cc091012a14f2b4acfa11ebe5a547bd526d8a96))))) (q (q (q (ReplayFast.packedGroup 6 0x4fba9c7c2ed20063e1a9bec2c905c20b8c7c38f8f040e0cc4819c24725a240ca9b9c2cb05160c029b3c3a314950bfe165828b05fe4ec499d531f89de41ea850c1c91f0205548508eb0a59b200490982511f2617d43098403084a3e72943d2bd1f090056009801502864b44122527f900e202492992c702860044122525f80d603f4071520585460c32888c41f08463e5c2ca8f98a21b022c16a88049e2f5464234846708d611b47c98f951f363e7c78b83f8a1d74b3404050e9879e5412850cef300d23e2c078825f007e01f43a490a11f0e0b347fe8f9f091a121c7cd8f952a7635760e481c51ab942867798f8b01e2097c01f807d0ea6209c3a887c30e92200485085f521c23e7c24684871f363e54b9f84ef09ce3e04873c1591f3143867c5825f01e20b44128830105163e22850c46501e24d747ca84871f3e003e0078498a0fb03eca8c8eb11de6097c01f9074a0f7052c7c05079a4ae033c9175077876a3e3283ac0ef00f93ffe07884989de7107c20d8fff1d6121de14593a48ad7400c7c3820b01e2204440e887725ee11dc20f8499001e17d4126400f883e11dc44c935d0806003c7ca856b1de63e6a838d5e9245d411603f825d04c63e1c81bd2bb1f091ece16b87b2a0634b747c14ec781163b1a814cf892047528c7c14d5d9aba3e0280dc25304b23e14758900327523e5a801cffd1d713ffe7cc81711f193ff607882db04b2107c72a4fa783a63e6a795c25305162222794c59d0b013c9e166806712252316001800d11893c5e0e9848900e218447ce80230d0a3c5c0714f21811a119c9b94f1783a612240fc85809e2b02047584f05a6ce3e02779c4691e0a21dc97b840107823bcc7c84f0585a211a433d4ef3aef614cc7c181c11dbb3e04324c1571f19003e1e08f91001e0efc3248f9d05a203c423480690ed24c543f487b10cf617d43008f8720d63e14a8082511f11192632482651d733ac4438c16b1f1919262fb841d05a211a432484011012212c7fe464985a217dc20e84690c92100c40487bf909619ea324c2d10bee11a432488770cf5192600782d101e21efc18085f7083a11a40348e5f1cc621c432386490cda3ff43f488110ed22074b5584990a9a15ac28088c08f7f0b443df88111ff93576a7d8f829aa718041e084770809182630786089a27480ca7c963c99c7137ca4b94dc991b32347af841f2371323620984191ee531ee336866b179931e6132825f21c12ede6468d1706e6334a5d7cccf1aa60dcc6894ba7974a322c1bd8ce2974b0ddc1ba8c78973332341bb837518f52e5e5cb8b99174e0dec5db4b97972e2e941b98bae98ff31fc6ae4ce1a3fa333a644cc8906f63382512c36514493ade96f82bc9d6b3ad481184551f2d3ad622c844f1f293ace07793bf1621353635e938e9a830cc4adf4d3f80be0fda67dc0e72ab131de02a813a98df204c2224b3980ba04ea588c44f2eb9294607784352f7512569958494949b004c1ff4a47948e433c88382551e95291e523825d04ae3c12523d0a304c63c62521c51b0de5289692f81d706b1259e4b38d4c94435b8c11a49e586ea0ddc63b457f8afe560407148f1a00623c476e82591ffd278608f819091e323c412d8eca920b3c9c4f2890513c23c9c4f289051e05284e1bb8c6e940f32c467d83731a8127ae5888afb16712796793826104c6095c78b49e184b63bfa4dbc66f053d26be3358bb8934b19ac43a499da9c60d2a4ccc41f08263d8a296c52d2ef5263e00f9390930f539c73b497983da0c4249cc36901224c7c45f48dd8d8e2372011cfa9004524d604a809301220d741b087190d5e14f2499d1fd24fe47e2011c023148d23fe47f89e50a86278247fc5470a9a2882011d567004523f6acf8ac091f75a0c27948f5811e024c385870f058923c612e82651fed008e06a802f24ae008a468c6731265213694385288e7b1aa435686248a7f026c2314293a82e198a0a9c31b2d0d026631884252035008e04c8a550526034c0688631126a008c0a988fd071e024c048836106ba1aa4387966e82a7008c14988fb11fe0c741b98153043e23fcb6c88f482a7034c14980d1067a0e1c01188ff11f60dcc063831311a223c2011c02301a2035406380d3119a0a4c00d802d071e054c795830b046624120a9c29301a60344132802301aa031c466863102a6158c814884d127250144c38a512b4626da0a9c023012a00b4048863102a614fc355920520f9054e149802301a2035406380d3119a09744c7838f012a024c048815320e243a48738521133226bc1b9897882a70a4c01180d101aa031c06988cd04ba263cabb8091071e40dc0318095011e02140a9907920ee3e9c818907508e2109407384ef05aa1cf4b9f4153aaee0a4c06980d1071e097401180d5018e233404a8153221a4114885852109de281a4c7c0d301a20e3c049809121d644440a9907a926b008c06880d5018e034c46682930c62034c06383131a7e246a149c631126a22fc4968292926b034406986310126024497c967710b1241612e826504c6428246aceb711aa3acc1458eb891ab0a341478f0281333ea404c48d1811e024c48240998132031c00d922e909b025404886a711a2155c29e409991aa21349be80990bf6294449a85fb130e1b3c52186b5012a024c04886630cce19a438a87170d561ab4b7c835f13d6) (ReplayFast.packedGroup 6 0x3e1c3248f81038204847c98787020e035c07082f105d63e3c7c48331067e09bc310818108ea147c1c040ab860a3e1c3248f81038204847c987870c0211dc05582a91f160e6c43887e51d620cc43f18f8e855302ac07081211f260c147c386010c923e040e0810701ae0b7c1718f891f1e081c9be833f066240cc27588a90fca3e6c7cc8799123a1dfc7cb82a9030102ae0908f93060a3e1c30086491f02041c012802b01ae02ac072891d073618340718f971f160cc423f847b1f1e3e347cd8f9507464f2445340ab82423e4c23b83051f0e19247c081c1011201943c39315258e1f047c5901b10e202ac75887e7800e4b923e0c6491f020c147c387e51f1a0cc47c780d70f811f9609087e51f2518360908f930c923e0408380250056035c072891d01c63e5c23f847b1f3640547ca4305860a160e018824c860b00c49718f8f060a3e7430686130b051f9623b86218c923e0404481c1020e1e1c39d458382423e4c7cf84770c923e040e0808900ca1e1c083803300620dfc7c5839b25c25d9c3b080e11f121dfc19f81810a3e546a1c0c5831f350c16324812102ea18c418282ef04910c16b7b873d0c4a1aac09141218c923e04019812103924ffc7cd41218c923e041c081211f0e3e341988f8f10e23ac49d786210bea1e1c06b87e3060a3e2c3e0c3a3071d0c1601996390f0e0e6c9d786210bea21c475882591d8e3e243248f8107020cc47c78f9f1e4e0c14044839320450c161cd8f27060a003481787c08fc70b8c1748f8b1f120e6c12c8ec6824321c475893af0c420e043248f8100ca00c430c93232ece4b847ce8f8b1f120bb41cd82651f1e071c090954906e61f0c3ff47bd819e495a3d5c6491f02009401580d7283204147c7936d06623e1a3c2c0411d663eac7ca4621806610321c0c78509123e6c3248f8108ca072423e8f97123a041c3c384831f2a023439d4187a5a226d2090c1211f16061c7c3837f85c209220c3c6491f02071c04580650f0e0cc442584650912122c0628f9b1f3e1f941c041218c923e040e3808b00ca1e1c01986211f064bcc7ca81211f0e0cc43f387ab0fc620141bf846708e20e4c7cb8f9b0f7a061c91347e788ca122424595491f361f9c7cf41218c423e0c090811f0062398430e933b278b038412547e78fce0e0299dce610c423e0c08f81210c3a505a979c6211f06048408f80331cc2120c979933b1f0d4bce241884b8c923e043c38033040e0cc43d587ad04e91eae3cd93c5136918863248f81038e0dc41368065020e00cc0ba94490302147c42586211f0e081c97987ab04b651543168f9c909712242418f9b0a423e52310c7870c923e040e3806529ba552442580330c423e7ca0b950b8bea19eaa6ec03308ca5154310c621082151567cf84730b5a3e52a24c6491f02071c04580650f0e1ddc06293af88ca1e16019925684df1e143f387b10f021e6c103833104de090c17d93aea82f00cc208533b8c3a1042984cf950bea0fe2978d4491f19439e12e80809dfb035c12d825d1f16497c75849138a3e160a40bc0250056035c072891d01c612047cb462389ce439a30ec61d0c461ac23c3c2c900624b847c382d91f1e0b347c5802b0f0e009476d47879f0e0b647c782c901ae0e4416d8f9f090e3e542458f93078a12347cd82d31f120b647c780c3020e0cf41aa8f830a423bf43c38817088d19fe01a840c848f17e416d825d048a1e8441387e90cfd009e01880d720f611b448e85f500ca009c1238f8704263e2404582d71225091e013891d03fe00b406b82db048e022c0468f891f2a0b7c10684831f0a497c7588255048a4b6c3a492f0848f0b6c032846d123a07fc06b8805262a1e6c3d8824706623e347c782e307460e1c19e830d051209ec99d8f88804f00b401381c9038e3e6c7c784891db540ce16d84ef0c0240ca960d547282d40c623682dd10093e9e7c781c702ae3e02731c2e52611397e3d092db10161d24200800900fd2cc616b827095f328247c343b581160a2c9604291a58e26d206bc2911f2e035c2358fa6837f209c24940d785223e5c48e80d71f0e06fc0e781cd03a20ed47c0491d81de3ae21dacf8f1f06542c16c833129b90a4675c83b52ab2035c7c383310522035c7c380dd0ef24b1c48e82591f16298e9168f8c923b035c7c38331037e0374ad9891d258a03b47c28f891f160a8ca2a47f38e9202021dac1d11f1d0e6e0768eb88523073c0e690311f01085630c824a81af037497081d11f1e07347c183b501be037406b80d11cbe398c10a820b04263e147c48361067e07a463a81e71666298c598854f03521e443c787090fe60a4457c839b05790ed643883b4aab3073c7c043b59d62032c06e92e104163e1412f8f8b06263ac47c6825f076a3e2aa9dc47708e63e4ca82d2471f29538e2778402a9bb022439d5417aeee3e12a02d76701163e229f7c2a3061d19fe16d825d08ca122423e84830cfe3e6c7cb8f95086e03bc790856f09314efe0778762a76304047c541db83b6052a9d4c4eb02de3e629d2c10127254e4623383c308894c16218841107923e42008c5f500223e5c1738f8905c23e2c1778f9f00ca0b24aa4884b0cfe038406e871d1e533ca47cd401185ce3e2404582e11f160bbc7cf8065059203c423689128017071c032833100162014982879b0022091a005c00b001a)) (q (ReplayFast.packedGroup 6 0x161c1f78f9909a218740ac8f8103921d8c81882d71f1e3e241d48351070d160e2c18af8880721c47588425007e119400880d728ea01f47ca8749090a20047cd931f0805160e0158f9f004621c475880d705b6091c9ba80e31f1205043cb92db0e92160c7c984770c41160e4388eb1260a21c478a424785b6008c4388eb101ae038423285830c423e4c44d848909063e5c7cd8f95086e3c8412381c50396081c7c18f8f1f120d54a9182011f09188621287308b0721c47588649000900ae01180d705ca038c06b802300563e5c4388eb1090e3e542458f9326ba202c3a98437123a160c7c3807b10e23ac401f860da6323e122c1c87121ce3ac2200cf8b1f0a0ed616f93ee87230c3c1448b30860b03f483842a98c3253f4207429188d2104c9de426f9f263e1c1668069123a119400880d720063e7c243848d1f2a3e6c04683c51de609bc40292f7263e0ffa137c1c91f0221c43118eb12e7e202c3a9808084930bd47cf848d1f3601a448e84650416084c7c28f89059642841da42158cfe08520c3c01101ae13ac83d414784b20e6c3a6808082433e040e38f04803316e42f84015802a3e2c7ce8f8d0902035c43881031d62006412c8f8705de184c518401984923e64081839b090200640c38f890e921ea40a38f8705de0482124c10309024d6a0c3c8711d621204040842f08463e447c986110af9051e06b92db258a055c7c083311f1e0bc41d293ca803321c475881030902035c04982eb19ca4e4c03880191f023e4c8048f9909d602049c0973f0551048606b806f0c265d04aa38f892a023e1205cc3c90c5900567338f8c800b008c1cd8f8b123a3e5c06b80730282226c7c98f8104923e04011839b1f1624747cb80d700e6050444d8f93084a02ec05b80b9000a3e6c9c4847f00de3e1c77e85fb002a49fc20040059f02008c1cd8f8b123a3e5c06b80730282226c7c984250176001409094e300de17ec7c34005884a201c40592530ea60e64002904482833ac41cd8f8b01760b9417082df1f3e3e1c7c485f904ba1e5c0a08f93084a397a0a0ceb10c923e041cd8f8b05c23e1c1718f8f066209741728f9f0bf20b7c7c4879725b61d243ce9253123a3e5c05b8141000a01fc21884091f21048606b80e5123a3e5c011839b1f16398c7cf889b01c63e4c23d80ab078a3e52083d7671f121ea40839501250d041e23988111f16542c50440ab884a53fa015c1051cc50096008802d003600bc04a80231f2a3e742378f930c225052008c03302423e4c0558f830022119423a846f1f363e54299844c8023009401580d7030e3e6c08381471f3e1234071951902423e4c0088f871de600ac01281471f3e061c7cd96ff1f160a444388eb1137617d43248f810f0e01942c1810704de0c149f181c7281a3e3a148c1471f3e00447c381871f36009401588712dfe3ac412c8f8a828f041c0c38f9b028e3e2c2c186491f0200447c3826f0f0e04847c986010c41051e0908f9300223e1c0c38f9b020e00940158871154e3ac47fe8f96820f160c0088f8702423e4c3248f810f0e0e44083860d1f3e18040058f8f05c60ba47c58f8920364e3c3cb8f970f42202ca9f8d531f2a48947c8410781c2160c0088f87030e3e6c0908f930c923e0408380b7123a0e6c7cb8f8b0f560b9416f81471f3e3e243bc8601052118362c180111f0e19247c08787020e0bc41758f8f1f12071c19892aa8723160c0088f87030e3e6c0558f830c923e043c381070a663e5404683910c1a3e7c1788f8f038e4d92306c0ab1f06061c7cd85331f2a147c2c180111f0e04847c9860126ed0e460708583030e3e6c3248f81020e02dc48e839b1f2e3e2c3d581470ee6204c1c8458382423e4c3248f8104934ea47c640118492160c1708f8b073619247c082ed1f1e071c008439181563e0c0908f930a3e14cc4568f9486ff12349d0426f804a00ac06b80e5123a038c23f8f96830f00c40c38f8725c63e3c0c38f8706fe3e2c1cd86491f020724018824d00224b820c3c26f1f1604847c983911f3e180430681211f2619247c0810705be0b8c7c48f8f0662061c9ed460d8c923e043b0891d0c1a3e5c19892f11f1d1d860908f9307223e7c300826f1f1619247c084ef0f0e18860058f8f1f1a0e8c996439184de3e2c3248f81039204847c984ef0f0e041c1728817060a4baa137c26f1d710606300901b030109be1cd86491f0207240908f9309de1e1c12c81810c023e7c1378305811602347c482a98cba3e52137c6491f021e1c0e481211f2613bc08392ea830351fcbb28404815704847c986491f021e1c04487c11f160e6c0558f9b08ea51ca055c2a91f1e00ac3e08f8b04de009406b80ab1f3e05d40908f93006600740c0846f1f2a1974310418185523e3c01587c11f1609bc01280d707361e6407186491f02070404480650f0e041c3b0877f07220cf40c0851f27190aa63e08f8b060a3e1c3248f8106620aa23e0c0ab1f3e0c147c386491f02070404481211f261e1c08380250056035c17288170f32038c0828f9708d23e34a39873b1f360cc49b38f8e8f3302ac7cf86491f02070404481211f2601943c38465090e123424087691f2a3e6c7cb880b078a13bc77983fe8c430e44b278858870350347cd42a984de0e6c31081211f26009401580d708ca11a4a8c80e284df0e6c0558f9f060a) (q (ReplayFast.packedGroup 6 0xe6c4388eb104b219240908f8f001e3e4c03880252055005600280091f0e0b341cd88711d62096432481211f1e003c7c9807101ae11ac23c84711f2e3e7c7ca82f125d9003e00880d7001e0304013400f80123e1c0078f97002a21c4758800504b20b34036839b0e62108c7cc81591f0207249d68f9a80db004406b80278296009a00ac6010bf600547cf4027801e3e5c00280091f0e0b344388eb104b20e6c06b80270bea01b47cf80150902188423a8f2880db21c4758800500123e1c7c0800f1f2e0b3412c839b1caa11dc0c0842309de3e6491b8f9a804f00140048f87059a21c475882590736018c0138f9f0c0211dc524802b8fce08f2013c00f1f2e00140048f87059a21c47588259073600542fd842524c63e5432e8f8921d61e5a007c3fb000a00247c382cd10e23ac412c839b01ae3ff4137841f08d23e7c39885f5001e3e2404982eb01c601b47c0802b1172009a015c1c701563e3a007c0091f0e21c4758800504b20b34234839b083e1cc42fa8ffd1f3e0fec1378207001e3e3c178802b01563e04a1a8091012a3e0c7ca83c5028e1eb440a827502f6111a055c1c9070100ae0048f87011611a44388eb1083e001416682590736009e03192be801f00247c3808b08d221c4758841f000a0b3412c839b00c64afc0e38edc801300141cd88711d62002416482ef05ce3e7c7c4800f1f2e11b40158f93083e009c7c2856b2a1621c47588005073600241738f89001e3e5c0158f93083e009c4f88f848057003c7cb800905de3e7c07088711d6200acba386191f220fe40558f94805700140078f9710e23ac47ce8265086e2d12013c03f04be01f43a887c326e5003ea2b800980de00144388eb101ae00247cb92ed1f2a009c7c980d9001d009e0048f9700de035c23e80e3005e008c7ce8619288d003e0048f9700de035c0078f9b08fe038c23f88711d62128c8888900801f00247cb800510e23ac40078425084600547cc8f9f004e07240ac8f80804f0b441e2846f011a0e6c4388eb100c6004406b880525ee009c98f8404804f0b441cd88711d62018ca3e87490bea4b02007c46f011a00247cb806f000a0e6c4388eb1001e00547cf82d1004e1cdc3b185f5007e551c7c2402790e23ac40e58f8f020e1fca007c00510e23ac406b802301c612047cf85f705a235749314009801221c47588f9d086e00141328b44801300144388eb1004e3e4c01585f50c263e7c168800f0012036612f903680130e6c4388eb101b200e40048041007e22647c88f851012179c10587c3270608da007c46910e23ac420f839b0e921d4c4008827001d00ae0138f93000a0bd44388eb101ae551c7c2803f04be03643a887c321c2092c1248a30804f186410a40059f1600147ce802b004e3e1c30c8a08804f05047cb8f8b005601c406b83a9004e11b42338f9f1f2a0b9404a80e2804f0ea47c68f8b005601c406b80271f3e0b949c380e3117e0e8c97c40279f16009c1608f8905a605047cb891d10e23ac40318401011620143cd89b5262a1ec43b487e9040e0e44171868104ea0dec7c744019f1a3e2ca0e8fa687530b047c4820705a621c47588f8d02823e5c48e8f8b0056018c07084650912122c7cd8f9f0722055c0e48f808723022c98a87b107210b064388eb10582095420042c182823e5c48e8f8b005601c401380d71f1a0ea49ba82c108ca1224241848b1f0a3e6c7ca8f9f011a55cc16d92c7080d0ea67c681411f2e24747c5802b00e2009c0028f9d01ae3e2404582d30f2e1e6c96384030752038c23284891f36101e0ab8fd91f010ea604a83a91229100e7c4808b123a21c4758806305ca0b8c7cf8f8f1f4e40c21d4c60b0c22199a160c3b51f1505067c58ee50057050424f81411f26009c06b8f9708063e541608f8901264dd49b68f87075201b47c088711d62101c7f382d90055101e0e3802a85833e4c0138f97080e160c7c382c11db9160e0a080d700de0b84466440788063e547c98f97080e4c9c7c34407804e21c4758935d10064ba410382d31fce4e1c7c68f9f1f4e2cc4171935288073e4c7cb846910e23ac448e814100c6004406b809526da3e1c83b83a91f120c4c9c38f8d05c63e7c7c78fa7221a1e6c454833120f50ea606b959926e90b0623488711d6224740318f8d07463e3c7d38331221a1e6c4da4247aece4c64162414181c2298a06cc41f20e900ae1d48f8e804f009c7c39077270e3e7c3008f93005600147ce9077270e3e7c0138f870c023e4c2fa83f91f2a21c475880ab256a3e42055c48f08e601042158eb5289a1724327402b9dca3e5a013c5f51411001600285f515f2001401180d70bf217ec7cf8f9305ca0b02002cf8d004e001406c9348800b21c4758806f1f0e097403680051f1e0b64090402790e23ac4013825d04c618347c3402780563e7c011863110e23ac406b8583004e3e1c314824726ea038c7c4814105c6022c3cb8f8f0f364b6c3a4808110e23ac42188f91280254ec81a8f9a804f160c0158f9f004621c475880d726da009c7c9842508063e5c23d8f95078a02ac405875326323e1401f807e88072474201860c804f119417080230022035c44d84890906101c7cb8f9b1f2a187401c8027249d187604688711d620b8401180d711363e5c21b891d00c6398483a8eb30ea21d4c3a68f9110e6209c32384990b92) (ReplayFast.packedGroup 6 0x41c67885510ce2517cb8c410789fa407433b94a5111a1f6c18e834904da5cda064c55b1bca342cba995c7294a4b5c44685630fb614e40ba972518b10206704806d1c7a1aa40408de51c36571c2b894a525ae5d4c1b38106810303647048cc71c7a1a9404086750bda17ac10f83d90192374c61f969303da34ea064c4fd2e3251acaf84081819238246638e3d0d52051ca52888d0f8e05ec254812117c215c42a2908101022eaa090ce3d198e03240a394a5111a1f1c0bd8e092c6a12a4a52888d1082314caf885710a46048415d417b97a258d461f4147819238246638e3d0dfa1acc27e8da317a2556c3378c3f02834924b1a40c99c1203247048e3d294a2234445884124122d645b484a90a8a15c4291953d02431104087c6770a4d03667048cc71c7a048408780d916d21a9c354802b0ab603640908e3d0c624c5c44687db198e030c59940d98d4e1aa471e8cc71c12048408780d90056156c3189317111a1f6c0618d0c80570d9c015410f8a3e15e408741218dae35b2087c631262e222c41986170dae1b0428e810e81b3036471e8631262e22343e38cc717c258d462940d99c7a18c498b888b10661aa435386171c12331c36b86c106da036401585791ada147470f810f896215c496b84f5066244aa083cde52d6a386a06cce3d0c624c5c44587d1241222344158e0900da331c36086a71a1a0c741bd80c119224f5c27785630ae2036470d855b0a7231640ba895881b30db430a86d70d3e19d428e919d22fe0e241d3871b0ab636cc6ef96651b1101b6360806d111a1b7c3208b610d821b84064c4fd16b1030619a84e910fd01b66638e3d0dfa066c35986c10fb603046f4806d063a0dec06484fd0952529464892d7203a220c445813f027a15c42da87d106660b6cbc9888704e21e0c0bf40c9998e38f4036837b063a37a43ed819b0d4e03246fe855b110e05d429c80d90ac649f206ccfcb021e4d42064c6fd0d660362036ce3d018237a441586fd0d6603240368dfd01b315144d28daa81af07b4396406d9056032471e86a909fa12a4a52806d17c22eac2b8854501030d9c958406d89fa20ac0408e3d0d520db40368cf081931aa435380c901022f1c1b6802b19e103265ec8cfd06da00aa060c0c1198e1f1caeb8c328187221c1bd817529664b5a060c82b018219045b0808116b1030641597a11896020461f40ab86ee480a040c4fd007d01b6b98827f0cee0d641b8901c807f12a41f08551099100aea5596c71f7e315a013c63f0bb500960ef8580802b19cc13f866480230d9c35f944e800f11ac0e58856800b1a1c24386648007000c00281011f160b2c7c482d11f3e0b347c380c30c923e044388eb1000e3e4c0088749259a061c2778f9906fe3e6a008c00502023e2c0038f9300060b3c7c782cd1f0e41f4943400780060b2c7c482d11f3e0b349098f868007001478b801500063e1c003800510e23ac495e8f8504be4ec2003c005000e01b43a487a90c923e040e08f83002a000c7c3803f1f16039406688711d62004406b80271f1200949434027aa6a07c4a51402584060bfa003c01500063e1c003800501ca21c47588063004a4b92003c005019a004406b8e61011602340448f891f2a3e0c109835524e60664339852f07420e1a001c0151f1a0e944388eb101ae001c7c28201000a039406680150056000c3a492db04861ea401f8f8b05fe3e2412286491f02009ca518a1b03823e0a003c02b000a039401f8f8b01020e4c00193c70ea1000e015800501ca21c4758807900da000c0034081807e3e2c01580150c923e0400288711d62009c00381c91f365464036874925b602047c98ffd14963e7a040c0050c923e04a8c81c91f3607047c1802b019e032406388711d62004404080ab0f0a3e42055c05f079200dc0ff82450bea15f2040c0050c923e04a8c81c91f3621c4758842b28023e42036c0050c923e04a8c81c91f3603944388eb12e2602047c88ef328023e4a003c03f1f1600ac3248f81000a039406788711d62018c42b880525ca37543a4879b000e020412283fd0bea103c7c9403f82020012015c00510e23ac412c93b0804f022c0449028802b00149d888711d62005412f8259004e3e141058f86802b001407288711d6219247c08f8f038e0054ad98f86802b21c47588015004b00fc7c2820b000a033497040158c923e047c781c710e23ac4031800501ca4b947c786491f020014066808b000600347c480151f0a083401380250e924b6c01592bb1f0d00ae1988242804f001406688711d6209649708f86804b0014072887100f23ac200ac6491f023e3c4388eb104be50147c3833111f1003e2cc85a08013082c8744005801e3e4c00a8005091235747cd4005801e3e4c4388eb1000a00247c38259002a19247c081c71f1e035c038950d1f120b341cd80250e921d4496d87c30f2e0c0443b85f505123e149598410804b009c7cb800f1f2621c4758800500123e1c12c802b27d23e4200ac0271f2e00540078f93000a00247c382cd10e23ac412c839b004a3e44020842b0ec623140469308804b003c7c983c9001e3e4c92b800f1f26120c7ca808d081a17d4012402b808210ac83a4027801e54947c94025802a00140048f87059a21c475882590736018c0154015801e3e4c00a8f9f08e6541200ac0151f3600140048f87059a)))) (q (q (ReplayFast.packedGroup 6 0x2a922c5c58b158128f667c8aab0252303a0a9c12902a50b5616c82d521c928e63a5807894670dd496b479795d231846f795c11c890d065d38bae83b75dbc1a0884f25a21e5a08dc11b03b523ee223853c80e31ab4923963900e2086433342c1896215c4279427586f61c8a124c37b10fd01c6923925709120c0406a96390a32145c27b86ad0d5e0fec0388a3104ea197c33985270cd21c5427183d9253a09247108e3b0dfe385425886d511f509261608a3904922eec6c08c252bba325a124ce0d04922f7c1158c4e85834a7437f86c7096228f45198a4b111620cc27985711b720b02525c6dd0c7e38ca519c4b10d8e1bfc5194a3d89621b1c37f8d8f1467150c47dc56511f51b5664086d519b109d692b92470912145c13a83011c3d09d692b80d500e228c4519924724ae122406780e12c72488c18086ad0d521abc35f84bf0cbe19cc333871504ea552c271902706a20d5caa691a921363f8c0e1834c9467491c92b84890602145c0a34a31826204dc01b47858cd61e12516c54b2bf5286e36695e6933310744cc49bb8c825a124dac0ed2f11029e1b580a691531bf445449a58aa652524bfc2592a71259622793908f3b15743ce48038d42200a3bcc7290ef10aae155929e92b7023c9b742818b860a024acc0e72ee5250e01d9790923b139cabf4899805e2262180c559293906ae0d58300922b19c4a1640f981f251da480c55d2db9233637e95bc80d701acb8848c58d6e524a34ec6b70d3922fe35c9486917b1adcad548b98aa6500a456c6d725710cbe2a9832e91531ae4b5748a78cda28f244dc5612b0d226600d8d7890ef15149c548738aa6570a438cd7d1b1a15a46c4486b8cbe19942458a5c90bf03d4a3b434da1160d3476a43b181ea0ec242cc05b2545213e0e0978090970a34bc143ab80b20f2c1f9439f873e0eac38d476783961d9a037c06f191a108c20d84151eb901be037884b085e109c7b4484ba35e10d47ac406f80de46c240bd1e922f920262ae85150e4e16ba401c6a50d5a0b9a176c2ed049d1ffe2a683e10a0e53023f9c6b30f26523442f868b13e91fa6285852310a2214c42e888f29ca27d23f3d3dd0dc51f962b4970e8fc71f5419947c38ad223f22c5d4e70b151f062e4864c8f631b4c85447ab8ad225923d0c6d7288a56449cb959c8d23523436e869114591e7628a84de8f37157428a8799823a504426f47878a2e525a3c2c5512be91e0e359923c8ef31b5ca69476d8b6658523b4c6bd146501be03791d0880b5e3424f85ae848338bc0bc8af2828b039c01d80790e921dc4400808700c6072423a839909de4b940098145048210123b0c25324c10a8604d8555242a0a823a8c225044e318239bc3670ab606249da47318d6a1adc6b9472f8cde5f1a38bc6650cbe1a0617586868cff0a1410e45e38bc6193a324c5150df5191e94a83328c471b24310c6b32641006633880188c3b08a42eb46158e020c74441460d90d65852023c04707ca1d7404f45d78d72220438488610f9e5ee42eb460b8b621a2c81e86608bab427ca5245b58a02574a2c1c4f9007d15aeb528d7707ba3692291c54d2c31128e30993f0888f06440cb81d90a6d10067ae84511eb50f1e1e3840116a10f561ea9256880f30ac201cc2107c2308a200cb41078e0f6c5a143c792b62d021d4c0f501610e9e2a991b48177200c3a583ff017601ea1d2c37306f634b21d1c10b0ed90e6e06380d103f90e463c986910ba90e061b2827f2f9a00a4ac7437f8ce654da1a4c11303250c0608981cd03250bfe02a92de85cf0f5420642e38c5e18ac33b863111790b4e2b3884e858338d46648c5d2c3e2faa13ad6451b6909be4a186648493009c31f9218848b08a4109832a847b19cc13f8365058908de1f084f0842b1a4490d421392fe1762103c095090a54aa102c70b0e2e0ef20c3cdb50cd638920c0c5671c1105ee70085691c39051e70f965b1c5d04fe71b85671c9504f6a2e866082433de47be871d1ea501be646842b1ed500260378008820f154c0949595099d032633a85f0810319dcb9b406d8192331c18c8e090d4e1aa4040836700da12fc71e86fd03361acc36080c3294a223444587c710821f44419975f020e12c42b894a109ea4b5c279813d06e20f1c192832706b60814024812d02ea1dac295808d0e5d041e35386a9010200ac70f40d989625aca064c06d0d4e030c7048e3d0d4e1aa4040802b18a615c42588367294a3704958408180da331c71e86c10d4e020467e80c90186529444687c72622312a064c4bf0336312ca4b837b063a13dc96b95611f6e0724024810927bd0206686806d097e331c71e819b0d4e0c741bd8081292e13dca52956125ae223409f813d0ae21f1c3ed8c532e665c94988817f0092412a040c06d0d4e0204061c4f7292d020603686a70ac238f466394a5111a1f6c061406d998e38f436086a90d4e3824040855b005601b467b831d06f60364064887f27ae22bc45887c70faa0ccc5ac8c3f04ae4c42064c37b063a1b04353856309d214e419a81750fa61f6c06440d986f6529496b888d0ac61f6c29c817501935c9461f406d8d4e1aa471e8cc71c12020401584fd294a222c904806d019221fa036ce3d0d4e1aa466380810056158c03680c986f63432036c0810ab61a9c29c81751c7a38243548cc700da00ac06480d90d4a) (q (ReplayFast.packedGroup 6 0x57744449284898733b46cf8b25063a36543618731213e130c6c584ab0a8a43842e544c399da367c592831d0d8617442618d670f05130e2a284c3204a309a592cd9519da367c5fe89bb1649174664f86c90ba21b72650d5691119320e36f93170d9232822e8c88f111a1cc484f8d6710ea17446b790351abd17362e68d9494271a0c34280e2874b284c6418a13074a336a672c683263a120ca364a1399ca0dcc5098ca09bbf377ca3651e98d6a55d241fc83f0a51477655d85551ad1468e6b184dea2e745cc2aa854f1ac945ce55c854d156d42be0669456a05b03349194d67a15e218c6b35015833a22927e6c51703f9060e0c191a29f931584a6184df096e06f2589cb131f9a11442278fc89f9b45cc22c8fcc88031004760d02d089e11647604b139f9e461422a917495fb2bf458943f38ac2530c26f84e5096e12d4b6a83f295fb08ac57e43f3a0060fca7e0d39d057d35f635586af1af92856be7861c8f4f089c50a82fb10ca1e9c7e049cf939e40527c4c9cf1f11314e4e78c529593273c5644abf939e2afa42cc9cf10b128c64e78a309bab273c6ea486b939e21aa103c9cf040d23264e788c8a3a3273cba651cd939e5f428dac9cf2ca546be4e7949e8aff273c2bf51ad939e5d6a6edc9cf1bb5468e4e7970ca32b273cb7f4c75939e31d2895c9cf2ac53f164e78fc48707273c1c14d2b939e34aa88ac9cf2c9d226e4e7889a93d3273c4f45111939e4dd2875c9cf2a593b6e4e78edaa1d3273ca3d502b939e40aa071c9cf01c500de4e780369ac7273c8fd49afa1025242431c66b1ad117462a285511ac5173633689ae8b9717342e585d10d391ffeaa8868d1c4513c62a883e10ffe1a2c346886309e11e163c291cca1cf08a42d983190e72508a870c4fd1b0542be3358d949ffb0d947fe50a984fe584c00a46598cb20d72850c3672e5e5b1a84fc6fd1b3d361e27e8d86a1370d9cacb5099939e2afcba88036a1171ac4840c9cf274d02061368080a0fb59cc5a2507b8ce61c6a83cc6ff243d06561aa81949d7b04048ee440188023af283bc21f28d541d68bf91030c024652838c66b2069416e09492b69fef094c7284f0d9e463c341298f369fdb19cc3304ecd9fee3b3412a8feca0b31564a5e504184aa4102828cd030a2a1a9c4d3504b8a3e1132822c6752f4540de8d691150bf6468a81ac6ff2e153e167c2905a99ef0c6467b4da786da19d46d35023816e01ea3ffc66b0ffd1d0e27e87430aa6408a2e6c5cd2aa140ce33585b3249540c61b98396a05f5cd482850298dae1bda813c55d0b5d408e27e8a10a037097c79250179f0a416280ac6af157e4026142835ea0070174b384ffd84fe52d41ae86ad03be4ccca484fe78966481a7f1c6b106ae552a4bdc97b1eee5c7c8ea473d8d5a1aa4357862b2d021cf24ccc65f0cca0bacaa5497b92f626647b74fcba48e149a45ec8bd064e1a5434d94329f8318dc8f94fb78ac213927d8c0fb02da51842724fa78b7a082c2f64bd9979e2f6427e8bd09f3f11443da4f9d809e48ba7cdd60b2c453176290909898a7024491f4407880e31041ed8c349893312462e8c529f333e3474e4f979f2e3f3c0788fc09f2f03a4075913e8f7b41e400f87bc9f1b3e34b608d950c8a2dda7c6cd9d2f162dfa3ded2e101c2495a298c3c90f79125e7c6849687af14c424283d69f2b2fe417d8d5a9f270d941ac4f9185f62fda7c7c46708a2124c7c6d32b01413e0636d8f809f171134a364f89a3f6138a7c3c37b19cd3e167c284ef09d246727c2d19f09d646aa564c6b1157f12ec25c8036957b2af45648abf135a23127c1c20b1e2e082c97082ef2ece5cda7c0cd512a3a3562794c043033a5452793c15520a93c8623684989e2f014411c4f15a8720384aa14f0583a616ba77ec5b91de72ccc38b4edd93622ce42f84ec7802a121ca484eb980ae08e2536c54d14d9347637e87011a393ad67198e0d0ad2391a759c0cf01961602758c6730b8e09f433045958b2a126a731c36504fe4dfa556c6b90aa604a4ae54aa7954e2b1c2a78dbc824712ec0914a9781124d8a4f0c4e9109d0d4e0eb835313c1292e54b8a4b155939868578fb1051a42f26bcc5b3045235e262ecc5d0ae2312a71ad5f31c69397e2b385651b0d39561b183589c4347f490594f69c3b57ac58f8e01844e08a45ca4ddfa48e18ba3afc46d0ebd3756b3483889ba70c3489f4dc181160b2c4024db9917a0c9a6d9c27f2e6d368e27384e920ad3636336866b179536061b68af0843b09f410e4d7d87aa18ba6bcc6370bb135ce36585670f91191e32383969abb5614bc743438fb621041a1869b10f5354e49e928f14c51f661b987d914c533f6b75943899ef1b248124cf18d66405a677c3c909b933965098cee991b03ec97747f38c7e19ac3f94c5780365e12362c6c50c761b7a61fc375174d30ce865914104a6440a5ddc63f2bb628b2555c0eb15552ebea0386e52e6d2eae1b9831d0e820c9a347c847108a1f8445a868e974f0e5c99293168c5b0f441fc862d2f512da6019802102752d0e10f959c968333cc3358d1096671a14a364ab582f25a9c98945258a4a5dba54cc05f0bce4e1254bca971497292c54c8ab4966349ac59c4a9986f62a6257cc0e727f52aae22884670e7d1a3e34796ec954f15342aa8ae494c70dccbb74a5daada31aa525c37506e6) (ReplayFast.packedGroup 6 0x4c762f3806ea62b428c7dc828f21c94be6217842322e13c8e97c8f2308363c7a97cc423086a44724bdc97b1e494af6792911f083e4492829d16b20a60cc48824d93a6324af41de497ba236106488f4871a46a2d7a2e7c5cf10e2397c6c94003807a00ec0014099813225ea81dcfa120754bc6ad68f4aa4eb4bc493a843708523d0293acf4b085645ea527d27525f1205e40b8a4f2b4a3d12984d3091e8a106c7a1530988465732982c49b00dd4be67a5918d083e460a459c8b30e41051e97c8146a5e74bcc8bb486790ce20a2980c64b12594bfe2488dcc828f382471e8571028d4be6b2d969b028d293e52784131e81077e0709300804b077c9bd8024a5e73d1c20c917ea5e346347a2843122e94bb62ad8768a3f747ecb5e51ff95d205e47124ac38a92151c5614d3b9a660f8469d50078cd61e0a252c50b19d212948ff49f98a1227e2552ccb10aa62a927c4cf89200d0e4636f888d111e21741c852e98126023cab852e58d2e13327c4c2311f1130f642f82c6984b153431049ad8e0e26b247fd57b11fd308e61185090a0630f2611cc2509fa308a6b0cd610a16140c6d54d619ac214046b252d99bb2140c6bb52d1834a518c16352cd8e5a5e8a963ca930a923152962c55d1f62145c4d38173096e07a40a552c18a66076496c52bf8452573a95cc2fb17bd2bee57d89eb044e2e1a958c4191e954aae337855107b61ffa951c79504594a7e2a6862287a710341e984dca52b1b6c0ed44f18a0e13c2794c0eb1e513c860788f208dab1b1c36a42c18d9a0b023f4c63f0fd1212e073884a842b1a2410a419583ae0652854c3652151030636680c08ec30b343b0426f84de19821c8c6b50721473603192e4a36b1bf4aa942d38a860b4a521c72714851d7e168875e8f43023c8e642d98c961e8210ac7030429002e16c800a99c75bc46714935926a46d2948c6732f951ce635c873892df1c044b7528f8ce24a420d8c6730361376eb288dda9afb1a9c6be4ddd80ba0fda2e8c5d10a0614246ee52878e161c3c15f51fb8a8a47ea7e6cfcd170149fe0c494daa13b2d4c31d8dc89b4342745844acdaf562d9255ece110c762d92545ca1115b526b64d68abd0aaa15246d04633999a18cc6684a89959a2a2c2a88a88959b154c2aa8c30957b1c144d68acd157949f64628c4ea1c3329c2aa8aa09ed329c431d8aec976f2edc5964da9999a19045964d7f96e214045b24d379bde13f47064ca598b6141c6214c878d8e1b2465a4bb78c763342503ccf9140e0dd46434b99863231f25a7c1d726652b566ff8d7e95971cf431d8b208e7b2e645db46a38d461cf20bdc17b0ace4fd2558cbcd0a9a2faa557cd3706e633d254dca9b0a9e15546524a9f953e2b542a88aca953f154c2aa8da894db2ac42a98551155d299e5368b4f0a9e299a3b3c4790ecd2a6e54d854d153d2a767b48ca30aaa2a727b4c5530aa22a6a534ca690aa643826dcc31902520f846dc42c385860afa7acc553025255f23c2c6db0f093bb62808d82958f3bb4563854715c13bb62aa85491b6909061208d1a813302647768f5908523da293ad5ff1e8a10948be5273a2fe10947a3526f844a51aa3ffd24b0ffd498e2a88ca8a4c31f143e8926ea4971a4c264524996421c8291fc55711f548f64648626a03b1af42f0901ca46f0db43b45233947a0caa90fcb5d0c7637ca90dc5b72b220f24b1d4b25981e31b45928c1c8e8f15343a38a1aa43334d43378bb4a42b157c3959274a4272afc29b520ba41659846f4520b8a96598a903cd6316c147ee2a88db491bb237461c4a699696155453450e18aa2299a84ec63b17e53f3631d8e4a9c0f03349a746398c722d1431d8d988c73191431c8b7c9bcf53a4586439d873a4faa5b0ca312e012d6606f848d1f9a409a5abc12914ed04f6128813c956f2d6455b850116ad2d6628384fd1c0e18ec5b049c5849651744e24b579bce18ec5ac4ab79bae18ec5ab4a7794ee19bc55b501d89a21ac2161cd2f05853bc62e792d69c6b1ab4b7185ec83fb033c06f81fc9c3719acb964d878aae1c6a6bfce351c3535ee0ce909c959b151c5664d6f8d7e1ac26b3c6bf09661ac22e1d717115d17062e185c099df16040ec853c99b712d467745c18d56170451884de99230afc75c82c299075e5426f4c278d86150c2b39270984311f41ea42a18cde0a8255ac54915692ff698894f926692ef60998036964b0dd480e4a5d8dfa48324eec3652e291e167c687849157159c51d8bbc8f0b327c641888d0f8e36546168319064a08a45a2473186324bfa30ac1251aad0d0e1bd96fd0ace05e41a188ae8ba3361c6bd45cf90e2159c2b88d7e83b7076c6ce44c386f64824981887f0ac6130cbb745cb8ace3bc2261c17511ed07ce2b388fc83b73e340f981db19da327c6cf837b19064f5c44685630fb65dbc0ba88f7098507ce7c681ed074a327c0f98d2889872aec0bc8d8a83b736746bb84c319da367c6ca8c9f063a0dec2e58a5d2a3e2aec32085cf025224f427e95570f8a1f4498181da8b9733b42618d9f193e0c743618abb185a04a481244c39aee33b46cf8d95164a130c2e58a5d2a3e43842e7c64106f60c7436186e11922223444587db0fa2173c0edc1db2509172e2ad8d9f0e6243841bd86c313ba1e14455888d1116158c3ed87d1110e5e4c0ba8539094e18542d98c211376))) (q (ReplayFast.packedGroup 6 0x1b6c53286dd112a2154445920909ae13641f589ed0e5a1da4152833b26922bd429381fd08992bd633b8fb11b2249245b38b6d298a2dca532c19f04fa16e494d801907d626667d49206928f1c641634871a522016411e45039896140c614467fa13e45cc863428f83b2038a0cfc9ed26920c3436d833b00320f64a06819f051e19fc3ffcc3b1b2119fe9d48af50d122c02147c01913da067c9a4830d0db60cec1ec940d051e0d3e6c8816d18650a3e371888d10564ea43ff419f93da4d244cc830d0db60cec00c85b91f520fac4388d9128c25b146f3819f09ee530c518867f27dd067e4f6828f00324d2436d833b061a21c46c89461019626642ac84b307da19c40cf872d237a5e6c1b7834f0c125cda438c01907da0fac4a3830d0db60cec2dc8fa9281a4ea45328e9b10e2140c581867f240d2c0e1c493ef2dce2c0a74dc6db281a4ea4532833b033e126c5338b491d32431a6f3d0c521f2094c89c4999851e27b418693490db60cec00c8fa9281a379c6c8946100a6033c92d8527280e3a6c3968fd1186648044f685270c1e19c400c85b90d7a18241b7899909a61c6a304c01907d627b42dc8fa90d7a445433f8d630c113f46a3080cd00a6147430786bd07d6134430491152a953a6e4f6801926921b6c19d830d281a379c6c881f928c1379e9d48b81158e1e0a0cfd40d0db61b8c44687db0f8e0cec00c85b91f520fac1f68517240e067c33fc31f0cfd2d7e5aa903516d92d5e11297bc95eb1b6c53486df111a1f1c4158af50f0629942848b5e960329a43c18de695eb1c1c5808af50a122d5c89848718db6299c53287830a162dca3ffca690ffe21c257acb150cde2bd2580cb010cde2d2a67ac173039e052a61dc0fb28c1041e267834b147a2b840838c54972f2fa42858bbe8533492c43a428f93da1b6c329419f871200644a3940d1d36432c7e89169172e292c9bd828f0532026c61d90c7195633d449e819f29115066a448347063a301a10ed3490439505e30885ad0a4d505613d9366a6cb4d941d2467f93da4d2433f40618db20182a08c72b1b0d3636284834a973b19ac3368b9c960f363458348e58d861bf498b8621111a2c1c472866b15fd503631889eca6f72e5c5258c710cde4dea6f3cb2f1bce188aa02c5570a712c1e583866f16a1500eb7090c4a7df301428183a4a72f4fbc5d650f584ba43d27c8cf9116fd46be33885b9272d2b268d78ac89e5b024c04780c701a63cb278fc2ad1e3e094c79a4ddf8b7e377a7c8cf911ab14fee5128192969b2d34b4e53f59b4a19bc5eb53ef8cde33ca9ded3bd16ed4fae9e38ccca7c709b42209406a7bf2e8c3378ca8a7bb094c19953db844e4d4a9e5c66b1b494f26355865ea0670f8481953c78cd632a29dec66b16a54ec62ae90b09b5b19b43378daca75f19c412693491f4d4ea6584866f16a52d362a1854d16994e9e3188914a73b28e45fb538384fe4e0a9cbc0610be1048e0c58122871b0bc41c6538f8d4a1a9c9c7838ca72709f49b353918cc2198c2e2844c947319bc6e647958f2a28e27d1d29100aa08f275dce330cd636f274fcfc71f723e8c74f8eba80c30f3c030538b98f64e2a1c6c38d284214e296cd4a925b14e3e17882e90cc1359eabd8d66a71b1a2c9a946038b66180a664c48d0e2d0aeebb0856d05753226335870893cb33244f28c88a717371c3378bf0976319ac3368bb0a7131ad4bd74d67a102359a9c1c35f03ae0d229c0c8b72a654df61ba837718f908de1f094b1046d2a7e2a895fc953b0d641c781d786b2075c1af47439496281c602874318fd29b654f8a9d14d94d561fc93550cbd33061b98cc0a6f75d3c6384f779eee3b129bac1fd27425d2447b925aa6e719b45f44cdd839e1e62188d6eb06211a463448690966716fc59995210cc931c6638837b06ee3372638cc7106ea32120a4c14928ce46f29b7c1fd25e94db6a33941103ba14e2906c1890ab612e4225853ca2170384aa04d4f8bf217dc8854d0fa6da3912664cd0f1a9e0dcc6644fe18d1648323f1c0cd019e1a1a390c6cf0e421f8c458417b82f63f828d4cf55233e107c8d4536d8cd637329b3d7c9057d4d9663f8509140d4d8e2ab95b8a6bb1c0468d4a9d86ee2a729a9c6b52b194cf68b2841d22cd389e99e8e26a643284c314523f889648fa81dc579207546f6b368538a077051c8c8501b9b1a2fb43378dc482f705ec71585651c253f860bd8e38937b02540478b1313793e868279167066244027bbd3211fc12cde04d8b369ec721f49f384319ec610c421c842d08663d7276bd6951f423b5c81d4ecba4b61c5a764cec904a63b2a7b1c4311ec610bc2138f769ec73d8c21a91bc96932dc42488b52968f137438a85f0967f3ce48ac841f22a510c680d8431085210ac7bd44319ee610c48f34a65967e2d1c532974f16914d46869911304aa3d5a978d2f123254c8621a841f1fbd4c269849320a69f491ca948526a6935d9c2519736a63f4c7c78c50298e5240a299dc55d143d4bceaea92f2a66b3c7c20a8f1ca6574efc3b180e71f9d4c9e8c6917b08b23f52992c0191f8a501a991c02108194c868bf95d11e8d4c7e87e841f220100160028660a373491c3088526876f3d841db8f6ca14f198433180952101406e8e091b9086e3d7a4b5d01b12d63c3c12c90bea03743d480d90a6a1b73c3c86d841f21ad) (q (ReplayFast.packedGroup 6 0x1ffa171c78317d509ee0f78060843b1b24030940d0db619c413d834503de1b7c966806103de067c10e82e2868b09ec1a243af80520d3e1c492d126ca500a1a2c6db00c2308c191c33b13da4d2400c867106460db49688d911d7a06c2191c33b13da4d24186834e84f719c403086bd242a0874a0686c900c219c435e92150dbe09ec171cc5b112a2154449880f111a20644f686db0ca617d400c83d9281a30e46368c2d0a9a1244291843b184e117c2b4937684f7503436486710dbe222c90486bd242a316c0cf802918da303c116c275189d067e5c8866f1871036609496a92e4d018603080d9033e327c55189f9195d067e60380618d92006406c83d9281a1b7c44688950f8e20ac42a8061159e067c900822d14225c9c56d422d9b4a35dc6748de8833f018462d8c2d020f2c6c2528c3880c3503436486df111a1f6c00c80d90ce216e403086bd020e067c1b48871282209bc13682e3045a28f20cfc107281a1b2436f888d0f8e03640cf963517ae5c9c53f419f96ba5c9c53841078d9219c406c80610d7a067c1b494111846006443880d91512503436486df111a20ac1ec81071885067e06c940d0dbe2234611882b185a30e45c892ab1885036619180d923ea503436486df111a03640cf867500c20da436d85f307da4d9c19183450483142c77640d9848232a4120940d0dc622340cf867500c21b6c2f98323075e03643598aa72ad221c467940d9a81a1b8c4468707111648243ed867506d21b6c2f983ed26ce024c13683eb1b9e5e4c679911504f636c439180d906e224d46da43af84820c8c6de424184820c8c1d78cc7094a327a1a2c7db06890ebea0686e3111a1f6c0cf867500c20da436d85f307da4d9c136832304820d14252827f19da5e4c6cf434584da09fc68697931c7909061208b450a162cb4a0686c90dbe09045a9889510aa33a45a2424186462dc20cfc323033e5034120850b193e142c8b9909f0d661b2431186df14ee22345df872f1ac109061918345033e503410e8cc709ee1b2436f888d0f8e58d426b8742833f09045d1940d0646067c33f8241068a17442528bca833f503436486dd111a1f1c21f893d024a19a444a8855111a1f1c1a2843f033e0c8c03086bd0db614fc9b485b9003227b4b7594c307da194c92d94070cbe183c304954b09a60ebc81d4241a81a10fc1a2849706464f7c12044978d9256ecb1a443f864610fa120c6e3255e16420cfc3450646503424b819f0c2e09043a18b5723e91e56aa796348e871d0c285909f22e6188c5cd474394f62e7c5e385550d92408431181250dfe530c5f0424189361b8c44687c70b222a9c5f48bbf1796431c2488eaa833f0c8c0cf83450db627b4329801907da4d2424b940d12d61b8c619922f02ca223406794c30fb6496c29394070c1209b41204617843a10fa24bc32309360d14a0684f70dc6223444a87c710aa125c29f85910ba22a9c5df8bcb218e124474884f7218e22fc74c825f02e2396a2e8c32317d116461129635153622fa29fc4f70646135c9ef9635177e140e5e5852317be15a45fc44d7a7be58d45f4449789ee10fe359940d0dc6223421f8a8d103219fc00c83d918b62a4c5c88c39092214fa21fc70318b62a4c5c8872f18710d16a0683232752299c3c18b80864707ec03042e3a04a408418d8c7c854b12342934241a7be4e5c116d7930482506210ec5030a16595a0cfcd610cde2e5a0cbc0eb092d051613f826e80c3018400c819f10e250340a293ef1a422e9c2e8414580c213dc00c819f10e227b47d486db07d60cec9a4814529864fbc1c486db0ca617d40cb827d1461065e87c8289043a44dca018888828b018400c819f10e227b436d833b00324fbc1f585b925360e247d48653282e45940a292070af2126c8b591670836173a0a2c27d1d62501c341844c80c3018436d819f003221c41c4828907b227b47d4940d0b9229040a28b3106764d2436e888d10560a948b4851d032e014c02c822c854b29b45038a11180908b686290f9200a012410094031e7e3f1c11680e70f29065e935965f07e22afc91f4149980a0e941fe873c828b2904a0686db0dba225442a8893101e22343ed89ed26920cec0308559096600641f585b9033e4a6c43883891f52194c8dc819709360a9419182e30ab212cc0a4814486470e241ec807328c6518410e80cb04da46f40ba8323068a379c59a4323874a279421f849118e2373a0a2c49b0712217c45081fd1b223e5c9d08e9f14ce0c8c8b590f922ca05148244323874a27945a48590854b21c41c4803704fa087415282e3a2d245fc7a39189083e0e92152c55909664dd447d421d834a518c15e4197833e00641f585b925363ea40cb8031240d05160a28f3e832f1b6c0cf89ed0ca646e45209349067601842ac84b300320fac2dc929b10e20e243388fa9006e23ec13e8eb1043a11249b3860f062e1c3c28b94c3080a04949b685631f8640bc1718c0880c300640cf887122661b6c1c4828907b227b42dc940d0d7a2904152965f24d60c8c0cb91af00c2185c307833b0a4e1d0c4d683cb244a5d54a688fc522d63f1c87c9167210a45bca468039038a019c22e82db11ad0a9600c83eb175e00641f585b9033e4a6c36d8871071209f415289990af20cec8b49191180a27942b285691a8e330468442a5948200640cf8871281a) (ReplayFast.packedGroup 6 0x1db631b876c91af19c446b49358a862b0a47dc6fd26f1216e35a885a8f571b343d5483f819e2d621f9c36d07e51d9e2a4883e85bb0b743b348f58d72439a472c5032131235e0708efc9113057c7d847e58a0e2eea3d0c6cd0fc91e5607b87a08e5f08fc71b4523aad23032116c66b1871060ebd08b088187089c10a40a78aaa3282047c061018608b405381fb0c2e1bf43ca86410a46023c397818305c62222291c0a70f2a190403080c30c2e1bf40fd822d0db6148c533872f030622268438b648f2b018406180a70c2e07ec444808f0f29222636d80610186029c29181fb0f2b38cc6888da906f6520c5664523804615ec13f92910612008458e85bf2e623b1c4398a130706063478040a78a46029c11686092f3e2e02304c66b1b9d148e05380611c8d060e68689bb16e1029e0f68522811f19cc2bd823d014e023c054818307063b1c3569081030a52d2291c22d00c207ec3ca85230c121cbe335872f2779148e98b889510aa2b8c3c18dc51d763ad42918d94901f09fc94888711f460074010905910e61ab49fd94b48f2b07ec98b888d0f8e08b406180610f2a203c3044873802a3b1c22646098f061824533480fa77a4afc9e347958d861bf40308ae3101e18840308ebb10e23e8c82c8dff27ae1e5493c480f95c61b0c37e86211d762ba44398dee8e871554538472f937633ca1a7c34f204117ce3648cb0845b08b4636439f9f7e1602116c0610db653d461c80c30ce6203c2f9872f0e861afc2b097a311ea22241cf822d030709fc8548f0113ba121c0c148898af608b698b888b2412316c607822d180d203e06185f303ea1cba3ffcc0706f6303a3d9c67304fe52445128a1300091cbe3978c39151a401a3cac3710cee27723a1cc5b09e2310a397c72f0cff1afc33f472f9512401c61c467f8ce64cea2f9c06118c1085610a938d0c41030e03080c30be6185eb588e468be71bf42c885f30c82185c17186db29ea589c6d446178c821b6ca7a8da916a6589c2aa81f514e117ce0f681fb0dfa1acc57185f30e121f3c3ca908716c632d4b1a8c4c8be72c1c3378dad186a329c6dd850124dd164669c8bec818707ec03086b30be61644583867f0dfa4c5c44680c30dfa2c1457f929f15ed164603081fb0be616449c58e010c2e5e846364617842a2ac42eb8b948b2301840fd85f30c2e58cc61c86c30be64c5c44687c70b222174b1986fd2d763094614461780c207ec2f99317111a1f1c2c886fd0c2e28545c5461780c207ec2f99317111a1f1c2c886c30dfa30947cd894f171d17ce2f986170cfd17ce3a19317111a1f1c39785f317911cbe98b888d0f8e1b0c37e872f0cde30943cacf9b18b2573c661472f97ca1534397474398ca333c5ab8bf08e5f406c3c146ddaf9e2a22061d63301862c6233fcb0d16f65e8458f461796de2d442a688e48c131e0cbcf8a8c8be730d4b1a8ca68a47142c29145d1a452059427245918cda2e7433592bf171514fe17689048a07024404a853a89af0dacacb44a58a1253c224bc36d25d9117e40b89bc887f2d245a242998aa214241ed829888773f1490943bb844a42ca1dcc0eb1f1d0ebe2ba844906010e2e5189058869f04944a542998d660a6444686dd0d12523a14cc82b05310d2e1eb865e868f0ab478f8f0a864712cc2ac8322837b158400e813903790d1665c8edc8647338c8de42bb8892495a13dc66f17f1030eb968b1480c35034030827b1952331c66b8c9f23ea153424896030ad232da040c6db0e59018603082bb281a1b2436f802901860202171cb710a9a2d4a15dc2e30ce209ec0618061281a1b6c3968323057600441a242bba81a0aea191d40d0db609ec17180610e5a19c406186bd21360d12171c323281a1b2436f888f01861acc9d482e286475034030827b01860c8c1a2c6c90dbe020644687db01010c8e1b5855b00323ea40c4920d200644544e7802a85c72dac81a8b5285771b2436f888f0d664ea45af91fb0f0502065c08081166909be18e8346843b067c62a9035187102061c580812f25030e030826f03de27b49a4821d0d92503406186df111a1f1cb1a82e3172e0aea171c6db003219c417142bb97d22f2c5f19643184e2fe2061c06104de12cc06186db00c209bc0f789ed00324d24338821d0d92503436e8497112a215415d82e3868a411215dcbbf0a062fa2137c2bb00c21b6c1919201281a0b8c03082bb0cea16e400c826f00521b2436e888d10561f6c13683d9069e5e4c717834b1bf10d3e683834b19f10c8e33a836d003200a44f693490d7a157c50f833b069e0c8a171c01900c20aec4f6934906da4bb417186750db60d1639680a728c20eec1dc8d9085c701841b6855b0cea1af436d8a1f06760c8c4f6801926920eba15dc6db13da00649a4843b05760cec1868d9124d6597c02994612dd24c9215dc43b0db601841a2801907b20874364940d057610fc3ca8bd885770dac364855b0dbe22343e387db105658d422f82e3179e0aea22fc3d917862f1c5d48bcd1c16049444381752cb10aee36486df111a1f1cb1a889510aa1f6c171854d17f22eb415d899107165e4c110955f0f650b8e26b8bd10aa20b8a21dc6db00c20d1400c83d9043a5034900843b087f1b2436e8497111a20ac5eb834b17c510ee1b3855b241a0624b829658868b27b49a480190ce21af490a833b061a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c8e847c1ab261f04132825d21dd1f06798825b1e351d861bd87a0852301a4046846f1009090e22c84130eb21ff497b83c105220f9c2fa87c0840308041298761059a090a4f5c2010ec2094cbd949c3938627ac60c822517652eae38c871517530b1416382df13092e9e387870b061a4cbc88882c496b7192cb914b0797a62d6c6204afdaece18a2536ca6d15f92b565838ad51c1d2e7e21894471dad2e6ea5a86ad0029182e34c86890c152e66a0388d72a412e5e35c95ca971f18dc2d98604971729346f188ba97134f94a84468b911a222c42092090d152e1e308952881d303a46e04a4d88ce113c90844758ee220042778475149a0e62583cad51c4d272658389c9170e094c78f84eb1dc12e1e78584eb1dbd2726156825f04b227225b9cbd705f634f2583cb0709d640fc8208ee29647368c7c24b2196422c8a5b7cb5921a6452412f8f5696b32d64798826321692db62188c211dad2d9e5b28b63a572350a5afd337177d2d6613082651e0d0416a1c810528ad2d5e070936096a3096c79c4b41aece282415e4b2facd6560a58cc4e109ca1a9c38686f2962b358c2704b0d8846106c79b4b079e3e42e2582d3e922fd2c0e5e5849117d12c06240868695f719c45424af58ab646f23b2c48d0ec92b5e87e847522092b3e32586f495872ddc17d8bec95630bec1504173966205ca554c8a118790ede1db9630954f13741f58a30876f0edc20f842b23652a8633a85bd045e17c254dc6ab2536358a54ac55d0a2e481c6b183eb09b92a463389214950f0f6410f8018950b16e40024a8389fe19bc24889fc950312cc35f94af2c6d29ee40192b50bd504f6105813c94ef1adc35c8c4294eb1ad470d4739916e1c8a347c3750ace1ce40bc868e94e70c6c366854f0dfa05e42588db7267e19dc421884710f21f842d8972a918b19b44624a298e4e28a2536c229044e2e22535c6fd2b4d29a617d8b9094cf299c9738b0894cf089c1158b1a94cb158409c90031aad298671d854d1b99297e1ef8c30942b1ad42a8903293fb1bf498345c38b86286a4fcc49124d9274e71d92ff1b39231637e822b1189273e5098626918b1ad446249c38b922bea0b9cc3b02e506f605481bc929f332432f49358ab6274c47248c58f2627f49a9489581e203b47a24877806a4e621c1d6c307051f660f681768f2f08d404747438cda4f6a39cc17910ed1cc68d0860122251b762d987388d2b09fc54e468baf325ca44e14623926a387c2a78ae082ef17240bb45b584fe5cc43428a9c8a470bd415045018dfa1bfc5b642158d921cc40534177842a19040bb8b52842b0854053821f2f7a029c10f93c7129d085661c817782ee140410a85550cd6029c10f86b31b52185c37e94ca8a0353cc10a44c386362e6210ac1770aaa19ac053821f042905de0bb84c30c8229ca261ca93014e087cbdf4177aefe05da1a7c441138505de053821f0cd64c5c446885d0bb60f744a78a86814f01840538dc5024f029c0308177098614041a78061014e049cb798e328a031a542618061014e321c0bb8ae3024e148c37e85b50a0238ca2dad5d3112a21546cb8ce91c65148e3598793118a5bcc71192771bca5824661417780c21a2c30b8176869f1bfc71241778a46018405381270aaa16d431186ff1c4a049c29185550d2a05dc092894b069d1a5603080a718c11a2e291855500c2029c34581270d661bf4878889d18c238342da831906ee26622dac061014e3332261c0a700c238321a7c0a700c21a52093c68b0cde018436e84c3069e01840538c870f2e1d0c4e786e10fb227e450a81270b6a3aea50accb50b6a330a4fccc4d0b6a31624e7c8970fea33348188d10933348243e880c08fb3342c2808cfe8f2f01840538c870dbe225c3fa8ccd20622d023a1cad7154240e455444c38dba0184345834f00c2029c7238061014e1c1c5d28ccd13762d0470684c323fe5a7c71244c39296130c09287c52b111b7603080a70e0e1a5636d8d370f2d1a2e0478061014e35420bbc0a700c233dc8708694824f2eac09383190d920dcc3ec95550c8e5b640bb96df0402095c95187728a47029c0308ae887230f84266434f901e406a061d48b255a15ea053c34f01865f3c0538c3881870e44053834f0c82023c36e86c90dbe223444b87c70fea4afc29180c3047a15ec07b82f5270e1a2c1ca40c38c822e2c4cc80c28a47018435989bb0a451b765ff93c72f3d0e46053834f011e321436486411826553c95f40a7814e1554335834f0e865e7c32086dd258e2a0454a931706ee222c44b84c30fea2a0c901880f14e9029e335834f0c820e441f082150f065e7c3358641014e38044078c468e870d3c04787432f9e155454247438cd60d3cbcf87430d920d3c3358641011e08541c88621044e0f843808b87182a203c60547438cd60d3c047979f17f51a2613693b2869f2d4c04780610cd60d3c3a18f81165a1a245c0434f939e27e45348a670aaa151c5308a6b0d920d3a4fcc66b0f060e441ee8b2f213e188a4e7c9cf0aaa297a4e7c66b07220f743c18c2e8d170dc44ee46898d6623321c8c6b307221a2c3449574937b15543358db8814f1acc60890ad152a029c36f46918a161a423f9c6fd0f251a4633587f307ba1a424ddc22d18c112961ef84a4935b30dc2aa8a90933319b43358b8a8d2b33c434486952049) (ReplayFast.packedGroup 6 0xfce1f98c2c8a0308bc1188a9487e70e546ce819b014e087c28083f3072a36740cd80a7043e47746b486b313a2427c3188c9f0f0a19c4ae796f524ee17346c7879328d619bc27b8bbf2dde2eb451897cd298633b46c583431b3d17361ca8d9d0336029c10f83f323ba35a41ca8d9d193e573c93b87850c6224541f686b313a2427c3c9866f177e5bbc54a4523a9c24c4a280d7bd193d0fce64f8d7702520e546ce92d91fe50e566cf83d51b1e0e5414e8d95213e360c39188af14ea35a21eac29d07aa34a428d83390ef2193c37d43d59b3e07bc1ca829d1b2a1ad46b491dd0cd623ea1cac3d5157635a414e8d951b3e327c1bb8d29185a0e545df822b06f633b41b1872906e21ad484f83390a460ef21eacd9f193e0dec67683771a520d8c1b883d525fa0fcc6c590a1031219621f9c3f30962360a1f9cd9f193e0ddc69483f32d3235da1f9c29d1b2a367c64f83771a5235a484f83f303ea363a1f9d675153d0f5614e8d95072a173484f85410ab615842af8d8b1aee15ac6c784ab2cea55421cacd9f193e0ddc6948b45053a365461692bf0f9e1ad484f837f0a82218c384429d985a360c1ea8d9f193e0a74676837b07e60e2474a8d29063a140428d83951b1e36642b4864b159e5a4c3858b428a030a7467683f31a520e246cf8c9f06f60c741ea916913321facb6943f39b3e327c14e8ced06f60f543948acf1b0636645a285010e8a22dc3918b3e872b367c36784f70a32146c6bb8d8f095215a43918b4d236a22c42ff92d2853b327c1ea8d9f053a0bd41f98d2906ee0e5436b86f909ee146428d8d831aee44846c743959b3e0bd41f98d2906ee30b435c8d99072a22b456183652d122efa456cd9f0e4e22b46c74ac39b06367c35d85690ae2363c6c581ef1b0e477433488fa872b367c1bb831907290fce616831907aa367c3948363077a07ec5678d8306e2363c6cc8569072b2b0c5a6429d993e30b41ca83f3177e2ecc5dd821f2b9e1f2c2dc86710cc21ee4136829d0cde35a25ddcc9f185a0fcc5df83d5072a1ca45678d99168a089411f90b31412428a5d9c3d50e522b3c33b87e3176627b400c9349285651846c88b449767360c64f8d9f043e573c3e2920914362cfe0fd8d8e87e70f5464f83950e522b3c6cc836310e2364c5a28b3f047e0fcc876922b0b723b1a567c6d7159d0fce64f83d507e62ecc8844871805221c400c4395985a367c3678d2906ee56841ca86770fda1f1c6d9907c976708fc6cc4b4d8d9e0ccc907887e967f19dc6d94b03844a5802561c23f16890f561ea8d991b3e327c3678c2d06320ce45a28d29047e0ddc32343d5993e427c36b864b15861bcc27b83d52b3a17bc33483d91b06146428d8d771ae236121eac3d50cea4acc56ac5b70c961b5cb1d92bb01c20bbc92b944487ab1b5c32585b712060b641e483d52c752b0e6168d9f0e161ca439397691a52363c10f9693115b15a46c14765847e173eb1a82fb263514061bd87b0862b0c5490b443f8ce65ea4bb38dde87e719d42db86d7288a192c5ad89030c4e0f5695d80e127d10e6e7e59444868312cc3b28579096e1404b6a8519073612d435786ab0d4e1afc25f843f07e607f481683d525ea50f45e1815702d6173c56a834123522eea2e7d02d287a07f497a88a1051215e435a85cf043e0af4bb388ad0cee2f240a38ac32351173e0fe92f5114215e40a3902d287a173c6468ac32352404c7aa8fd7202a4242561c3a51496279460284ff1fd235ec7bb4a6d883e000a2e7d0dd1fea43047da90d120de4364078808703860b3c76a806908d2592a21fc4b30eca15e4280839b046a0e24561843f14da0e942e790d0887f12cc1cd85190eca14045618bc302d608d42bc84b5087e488c533814721be3c4421190d895870e24186857915aa0d042ed9146887f2f0c0b5839b0a321d942808ac30e3210fc2724ac382d6146435786a70d7e3f240fe83d5087e01ba280cb3f0eca1aaca48850109a61d9428c839b111210fa280c519096a12ccb1784e503fa1c547c5443f89360c34259857907b210fc2808ad51606176e5618d508a0312cc35a8147046a0c3480d85791606176c2808b4d169243749498f9a9607456c79d843522bd176e5b185db16063dd412f90dc8bb73f9417d84ff1a9510fe24d8235061a406c2bc85cf177629b42ed90c11e224374132843e967f0e6c3b28677167e12cc2e78bb317762f265e48d690b9e19ac6cf909f11fa32643a38c969793427c68f8d2d1a46349433587469777326c69388fd1b2d2ece35a86b918552cfe5e1816b096a58e43b28519073612cc2fa86ab093621f403786131cce2e2459f883f177621cc5d94bbb97860e6c28c84b52c721d9424d86af17762f1e1b285b49787146425b86a70dee33d43868888977705ac11a8f9b107d2cfe41f8b3f1eee27ac95e4bb389fe299c706483fa1b6435421a841b1e151d96259839b0aba5b745d992270d4e1c9c0f786ab2746121441f87652ece199a5d9c6a70d56202420493e5273e0384240921c96bf2f8c17d8b6a8bb729b42ed88650fea34a45af8b4487370e6c28c8b19896a1a9c355864b2c7612dc35786bf0de62c6438580092ed10e6e0498095280e035425993a307361574393851508090e6e1cd8c572c5d2ebe3fa96d2975b08c411780368007000c03d4361a22a0d823fec6b10422)) (q (ReplayFast.packedGroup 6 0x41cc7508cfb033a0a2414a8ff92146045402d885927820efc2e4906884e7032c06680cf21d23ee4081910108b2031c87590ed01f63c645f08cfb023301f435686a90d5e03347418289051a3f8c87240e99e3200ec876808700fa2f84072876312fe3644107950880fb207413990fb0232031c067807d019a43ac87680fb1e3203a48818be1020644044ac8cfb0e921d4c14687f7104e43949a191090cba259487f42738232031c067807d019a43ac87680fb1e3203a48818be1020644044ac8cfb0ea60a2414a828d104e428c872934300be242488485e70cba0ee423390fe8233031c067807d019a43ac87680fb1e32021c031856317c2040c88080e51d02114422d845d08b243fc87d83cb11c241cc08c910908da0b444ac87491022215c33e867b03865a2a08cc07d0206440422890ff08b243ec1e588e120e65dec1eb852d018e033c06690eb21da03ec78c8be10cba195c87282cb051a0cfc08c8272867f3a0c19e833f21f20e841c640f389d6053c82140e980fa033c9d0407d8206440406780cb019a3a0c882846b01e603ec87481011e323ee487680e921fa01f41dc8b87081e35f492843b997c2040c88080e52a2626d203ec0f301d243f406580cd019e040c88090e900fa3ee2074c0cb019a033c0819101220a43a47dc80fb1e3200ec08090ed17c20ee487f849508b203a487d91090796496c1688531122e25fc8358d908a63440422c90fb21da0a2414a828d0136428c872805f041a242449a85e712ce29c224ac3b921fe032c06680cf020644048748fb9010e03ec78c8063020243b42358be1092a0a34872865d22120b443af8ff10ade4f3c4124495819603340678103220243a47dc80fb1e3211ac5f080e5092a1ed21dcc1032202032c06680cf21d23ee423583c5020644042288be101ca11143fb92a881e7040c880910508d62f8407990fd01ea3ee407d81011e3243b401d80f721fe11441aa83b905ee420a07bc0fb1e32040487680f7020644042358be101ca03a4249881f0eae2f443da40e9820243b407d8f19020644042358be108b2197487d90e501d2046629887ac81d30a3416583cb00d209c4a8081ff214647445e680e9038a0724839811920852f363a6906b13692f260a69042952f2f8429840f7a21203dc08090ec8a631d344ac41958a3e496a07bc10322022f8479088210e9a03ec5e640f3a20a2a5c07990ff032a3ee407b8530832b441454b80f321fe065478c80fd0a6343b416882cb179e44220cac103220211ac5f080e5285e2f844ac40f3820644042358be11792208440f874d10261d5c07990ed01ee03f45e68fb881e7040c88082cf05a20b2c87c90e501e63ee40ca853121f5065645d8eeb0a3e14840cd819520e526d64bf894281e72f840798f1917fe26d48834bffa212040c88080b912ca43ea5e4cbe102064404072849308a23ee407b8fff21d92a5e003881d81ea3ee2003c103220244142358be101ca033c0438007208601940e48857103a124c03ec45917fd001e0438103220244142358be101ca033c06680c701f64e9478c90ed00c600ec6068a97000e41cc87c8bc900fa1d4c4138ffe9793046478c803b21da2f84081910101ca25fc4ac874b0ea61d5c4138bc91e42302a606c03b17c2040c88080e50e92207403e84931e4225fc605c459221202e487d43559e3200ec03190ed010e040c880846b17c2039406684510772124c8418289051a20746c890e5152e001ca90907306aa43e25f7d3e921f92f865f080cf17de2ffe9f490fa97df040c880842b17d703ec78c4be582da3c625f0c10301f64c7a050c28901412f660dc907297a733ec5e8c28d179f19748724bcd92b23c625e4c0a1013e0a340cd953521c92f0e83994fb20852efe7d39394951f062413f8a8e97771bc48a94ac9845e08c45644bb3843e50325c9c6d70de52de627d9066968b49646354b43ae0e1f14941930329024f8ca444b3fadd60b0a547cffd151d22f635b88bc96473f848f44b0da4560b0a585c7cf257d2a4641792e4933b19bc35c879291df1af454848c1933a5bf241fc5650a8623021eac6fd2c090e96912977909364f941f7976d1f76535a0b9c3a502aa0f5439383a50b5e202437d87270dee183c3f192ef0d4a157c38a8172874b0f5439386f7101216bc38c855f0aae2c8c35488ef107e073c0ea814b03f60074019926b29b6375403783a51b0645ac8b284e722d120fe1ea86fb0e4e1bdc30786a50b5e157c38a8809107e05ce32781730be120fe1ea86fb1646202458585e707dd0f5639385af0e2a1c642af855702d62c8c58682d9167e399c9f88541101207ec0ab83d500de0f6442f85e7058e20fa59fc87d07a92c8e3938b870de61b5ca944b0d90120fbc585c06f07a920fe5858b65107e3c7c5b18b0d12d52c2e4e48b2d16362dac5ae8a7109620362561d12522b209647b949c9939225aa55dcb23202d274632a8f98929f15a4aa28a1a91c314ccbaa48b78116509a456cf232579218e28f857884f718840f8c27b1b9d038e0f880e28ef3253c29b465996161964631961d17251be603783f28cb32de46318bee8bff1c9c47045cd8dae1be21f9c3f3157607bc2e68d8f072a30b43188d9d0f0a27b410f8c9f1dda51aa2e6cd9f072a36743c28c2d072a367498b888d0f8e173410f95cf193d17361ca80611b39) (q (ReplayFast.packedGroup 6 0x410c10c840922020abc6c1403b80761024880403b837e3ee401d83c902ce440c08d858500fa114487f8095090616b4528800708d611b488291090aee284c208407d82ce440c21a89590ea6209c073811b0b0a124c2368467221243fc04a8bd300fa43b20d0d101220e064623e840a82cf059c0c890fb09b206820c8c11b03220e320dfc00706aa0bfa0b3c1671e3243f41ca9101263e11a41c390fb09b20e1c87d80ef06aa046c2c2800728ee5c147dc83cb12b243fc3a98451037d0e562d4811a870f0d5408d8585056e5eb49ac921086f3439442590ec82fb07043b8877d10ae4b740be82c906f20cf41c390f8871b16a4880435583de046a1a9c59d22090d464ac80e728610cfe23f800709410c0678c807f12b2259c52392fb1f710bde2288fb8828720043b883ff0026050a175c15f1e310b567dc800705fd0ade0038459023f0bfc7dc411b823e046c87d849b220206460c883f285570c64930893c823f046c87d8007023e407c8808f9d0af2147c78c97ad0e921fdc45d90ff03ab12143d7411f823e44120e5cf9d1e31047e881811b21f6057c0a68f19208610bc2748d828237001c02e81cb21fa0754881811f220a139c08d411f83aa047c8818d6d039643f480f910108360e520eac167023e14740e5849b263e0e5208dcd830846046a0e5c11f034301749f3411f824a12fc24d9101023e440c15590fd03aa410c15782b71e3203bc0e583c905aa04d46148ab90432143441c883b0ee21d3c42789592f0e47240d0421989d2086216ac2ab21fa072c1e4849b2202047c881858704334ffc88241cb856e3c6424d9101023e440c15590fd21f6536410c97ad0ea6209c52681ca856f001c7ce42af800e109c21a90fb1e32017491741d5823e440c24d910103aa10d40a78f1883ab047c881849b22020aac87e82af220a161c09a924703a90abea0094d924b9075687f9105060236240ea974a8557047c881849b22020a5620d83f281ef03dc2758bc881ef25643a7883b0e921dc408c850d21fe161c882814d11c203dc821428788d609ce2c38a508433161c93391048397491c87f41918856059c78c411f89b243ec24d9101097e064487e8167248e3c6487f842b00825eb422783c3023d064626c90fb0936440425f800708260f0409a816705fe3c647dc80412f5a116408fc9710e95046e9178f188233108c07240f7909e41ca074c42309d60396bda8958818b0bac87240bf87263c6407780891d0602fc1d083b321f243b482f82cf21ca4efc4b38d910bce0aaa05fc059000e4d7c851954d056e0abc8768d912586439204fc43707e502760ac904280fb11b42359109232a4412023c459008d001e04f910500fa033c06580cd21d204047dc90ed013a3fe405f8781000e0a24146811921ca41cc0e28219050e067408593c2800f02fc3ac80cb019a033c8748fb901f63c640038103220251647cf90fb24b643fa05fc0cb019a033c8748fb901f62a5c78c409d8196033406790e91f7203ec78c803b0202001c04f910500fa1aa43578be1020644040638e83022a06ac83981c5013a02fc1078859077e03144b38239046617242f3828921f61164a2c875d07cd031603e80bf041e032c06680cf21d23ee404380fb1e3200ec08090ed0206440404f910508d62f844a1932b0e960b3c16882cb0eae43e488490e506a20a1c32e82891f3e43fa05fc0cb019a033c8748fb9010e03ec78c803b020243b40819101013e44142358be11b22428c4a1932b052a1d2c16882cb0eae44248728f9f0cba43fa04ec10121da032c06680cf21d23ee407d8f1917c2040c880805b00ba364485190fb12860a549a09458800f027c03e86af0206440428f8007013a41cc29c87150e3203d47dc819d1ff203ec08090ed017e016c02e8d9121460b1c87d829508b22bfa05fc07d0a3e001c04e907301ea3ee40ce8ff9022a027c47b93d0813b207403e800703360d4c87c811f019606441ab90e5013e44140e58103220211ac072809d21da03f478c8063152e443204ec07d000e066c08f80cb03220d5c872808b06a643e416a809f220a072c17a828d17d6040c880809f220a11ac03e86ad0d521abc5f080e51d0601cc031803b277e2aac39f8d9121fe11643fe90fa800f040c880809f220a11ac5f080e501ea3ee407d81011e3243b40038587220602fc0ac9043013a5df40749072813b00ec03180870f021ddc3a6875b018a250c17b809c81d3040487680fb1e322f8408c88a4817f027c88281c503922f0a003c10101f603d47dc809f220a03a405f800706aa43f407b90fe81d30394081910117c2027c882846b01ea3ee407d810121da0e3413990fb00fa15cc19f9043023643e416780e8871b21244118498867f027c88280cf09de2fba139c4592d5a3baa04fc27321f6031c06780cd21d643b406590e91f7203ec78c807d0d521abc5f0810322023a0c4ac87490f52027c22890ff07962384839833f114a06747fc811500ba00dc42c821921465404872433f80fa03340638289052a0a3485190e5041e017c88a8286813f2f844ac874b0eae00ec03e86a90d5e039406680c71d0633ec022809f05120a3408c90a303364394839820f00be4f04143819d222a0fac5b48ff884e7031c06780cd21d643b406590e91f7203ec78c807d0d521abc5f0810322020394741845904e6) (ReplayFast.packedGroup 6 0x66c07990fb022244040d08d82816302bc8828441029d02be242803b1ff2044c839810b01ce3ee48818007023e43ec0cc80b1015e4edc0cd80211e324f541d1844d0ed602dc28f93fc833300ec7fc811f21f6012c0899073021602240738fb9000e0a240cc804d00ae3c648518063040e0b2413c90e5040609c43d687350782065a0ccc11f21f600ec7fc811320e6042c0738fb92206001c96f819b27aa1dac0dd867306da066c1eb848520e602540038e8320f6081c0e9859f04f24394a0f90f9205646f49c8411f890a039c7dc80071d065534296947706da41ec0e9859f0b0104560aa8f188227039c7dc8007023e4414089819b28d206e2089c1152202440c08f9105090a14cc92d90fb00763fe40cc904302124f543b588012e86044a0ccc11f220a039c7dc81ad2e79047e073811f1f710456741800701ce3ee408a9105023f110408f890d029d047e07381ad1f71045629981d911c25ce401980210b8a06cc0cc80af0ce652442c992d481cf440c04a803b1ff2047c78c80e7248e43f42118959038641cc0ce83a3022a004c07b90fa8387047c220814f220a14cc9138441023e053c88285331e32440c92390fd0846121407391010026066cb9e92450396410a08fc1c307a2488c0e18483220600ec7fc91010026067483981552086047c7d59104823f03ac23584e9023d070e881803b21fa0a1c87d81112202106c0e14287a1fa440c0aa904300763fe420a8219038608ee9d6910484335d1492a891c838743f4881803b1ff2440400980eb0336067483981552086072c2d091050b0e070a0e5c5850386441429981b900665d520e1c46908ea4d320a7d10321fe00ec7fc8f19007a01e41439100829b10bc1f94079800e5de2021d7b500f5004e01d8ff900260106084904302160102009c03b1ff2010c880801300f2440c0a781a103863c644ac874b259604b425f88a50512053402f823b0bc2072c876828d268a43920e5c671000e5bea0a6c289012e001c0a695272629070e0c88012837f0f2c85285ac8357055482141a18836065e92390fc829f01e4009803b1ff2010c880910321fe11440a78f190323001ca30414f886a0d4203cc013220203ac01d8ff9008605b478c814f21fe1144a8b83510eb24c7c21b876f0792441c09684bf00f2103428e864b07dd053e0b68f1900264404075803b012e491c87e8a6d0e921dc40a79105073202720a7c03b01d6025c92390fd14da0f2c04a85992eaa16840a7416789220fca009d10121f63a8478c8013084e011a009d10121f63a8478c803b1ff2004c023c16d2205004e77587590ede03ac26293d50026011a0a7c51f022a41ca0a6cf19214643b46c885a2823f021c01d8ff9000e04240e492eb0592314a08ac03b1ff2067408587490e961df43ab811502fd045e23d935a822b00ec7fc819d000e07140e1910521f212144f48edb06f1044e2d690fc82230f2c02993b881ef147c91240f3923a59e49ea407d82120e6203cc00700fa518403e83c90b0a440401d8ff91e3200f4077925708ca01e488384372f7501e6880807d0792491c87f80f324ae1224882808d2c72442423292b50bea3c64077803b1ff200f4031858515320b7492090f910421d3403c8d91022203dc7dc4111832e0a24a2140f7879201641f840f388a20fc402c8fb880fb01f487d858522021664882846b17ca10acbd680ef285d0316bd69359149901f687d91012206109c01d8ff9098a491c87f844f1abd00ee01d8bc8808353ec839403b81e643f401d90fb02ce440c1aa811b1d0601f40198115022e044c83980c502be3c6402080f72202064418087490ee227841a940f782be3c6403e80f321fa00ec87d8e83070e11b430d9108818b045c08a803301e643f401d90fb02ce440c7418427085a068203ec03b21f6059c881800700fa10bc0e5407d807643ec1aa811b000e0314882859d22020adc0af8f1900fa047a062c0c520e6059c881811b0b0a13a44f0877b24a620f43a7850d097e0bac1aa895918ee3ee2062c065007643ec0b3910301ee441427481c902be3c64062910108d60e1a062c35528b600ec0b381ab29b2057c78c833d0a3e03cc87e800708fa314c09d82c90236161402a805b1f72428c043895901ce1d24b5087a908f2540c062910881ef0d540ec81b9069243fc28f803b21f6046c2c2859d02be44045c58f1881e700ec87d816722060d5408d8585082a03cc25f855d09ba045c0a6904309d65dd441c88010ee211d4b9f884f220a2f6487f40f3800e0d5417f8fb901e644041fd811b029a410c07b859d15ad03de1aa8167220600ec87d8415023616142759413100e494c41d884f0a2641cc0538113136103ce0b39103007643ec20a83550236161423482b701d60e1c2498f191042053c97b9743208500ee0799101007643f40b3910324523c64211816701e644049148f1906aa03e47dc803b21fa017488189590e921d3c3b8883b01ee12fc09d81110226410c83984eb109d03de0b3910302361614bba8bc881e700ec87e80f72e0a059c881841b08d20f2c87f80f310420bac08d858501de06fc17b849281e7059c881841b06aa4bdc3a6973f01e63c644ac82d481ef0d5400380f7079643fca3b8fb908a201f417540f7897e43f40af8f1902ce440c20d81bf01ee3ee201dc16722060f2401d8f19029e)))) (q (q (ReplayFast.packedGroup 6 0x303a03dc07918aa31848cc817680f330e437f854718da1b0c03c89bb1c4501e663694a5111e018428f86b312be140410e406994d22c6a032c7d918c1015e11f8000809b1ae40a0404b85f6010e1bb95a080832c5c1138b8c807b010401e804317da2ddc63082252f7a3332021c041007a299c0218b9100935ef45d14043807a01040218049183a012c85686de8097225c3fa9336809300f402097a0808f157c053404383062c6a020c03d253a08d42c894f5067636a4020866d2bae190411581770f9e39d438481ef05c5010618685db07762dda01ec30d1f2208d432c833b216500ee7f7900104be3b3a007d12723da18048ea4007a25217ec8eb40039e4a2d447bd40018006440405780008007000c87f800f21f6001c78c842b2f5a03143a4874b0b0a1fdc03c88bb1cbe4412007c03b1ff2001c78c803d00020f242049257220211942449105001e09cc881400f80020f2492b9639256a05640008489220a001c78c8409220203bc88484650bea00ec7fc803d00c6000c87f808d20860724020800f21da0b4416e91cd21f2259c6c881df261e179c02f81af287d01060038f1901de442400190ff011a439416b87bf1fb1003e8848001091244140038f1901de17d4031800321fe023400782dd21f1003e0709436800f06440b69103000e440400190ff00763fe487d804b0786109c22784c507ca1fe43fb8964800f05b491481ab220643ec00392ef2146027401d8ff90212019400190ff0786012c04680410e661dcc0074041800643fc1e1845500763fe4262804b00860fa40848223025e01043b5404380763fe43fc80418ee2003eba2823a800300040aa800121fa3c64007842302b2440a007c03b1ff200f402180410336003c00190ff21fa0f14034808d1d060394b9f80bb1f72202c96581ad0ea641cc03f8b3d021603b4399812b21da08842cd90a300ae1eea021c0430002055498f4043a202000402180ef0229010e00190ff001e43f4b9f880b0ea6000401d8ff9167a0452020c00f000243f400190ff00763fe4020910102aa3c6498f803d01de010a020c00f0002000c87f90fd078a00ec7fc800702aa3c640ac803d220604642118fb92e7e02ec07c88070ff643ec41d973b098a14446978126801f00040e790fd008e440c2739105009a003ca289100801f43f402391030002003c0aa8f19084600ec7fc803d000643fc02080ef21f601ec3a5875729f641cc7948048809b43f4023910309ce44140078001000643fc23785850b3a440420d8115000643fc01d8ff9007a03bc062807b21f61d4c413849308a2012642f8fb8808f0564000400f8002056487e81ef0002073c001811d29f6003c2ad853c801f440c27385792209000687e9043001e000427580468003000400190ff21fa0f14237804d000643fc87e904300020f14237800f00763fe40848069011a001c42797b120e643e497790a30092111440a873504064c3c872400fa08643f400190ff00763fe478c803d001e02c405b973e816300ec7fc80012086042400190ff21fa0f14237931f275a44141cc804d98de1dca007cf190002410c87e84ef09d64414881800f275a4c7a007c03b1ff200f400190ff21fa11bc007910101de544c03d4041800643fcbd680ef0081003e2cc833e800300ec7fc90430212000c87f90fd08de001c0009101016243ec22a8fb9009a25540079239220902de403880b24a61d4c81196de809b00ec7fc8109000643fc237804d121a0ec40b6819b20e6440c0e0841509d64f540a1876a8163410c000910121fa001c0588fb9247244140e480b71e3205b488184eb00763fe400190ff08de01a400396df0eea518c876849f208e120488440b7800643fca2580e9220502c682180012202000c87f90fd08de00ec7fc8e8301f206b483981c1016243b49148f19007a03b405b944b220502de21184eb00f6050c3a440b181f201643dd859a800300ec7fc8109000643fc87e83c500d202340038451089e3ee487d805910be55341d8819b037641cc0e080b101de03c478c90ed02da0a9c159910321ca428c275800104064fb2058c1c100763fe408490fd000643fc05887730eea1dfc148817f0592148488281d321d2123488482d105ae43b415390e481630704247803b1ff2042400190ff21fa11bc034808d2dbe0e6427591052206074c0b68f19263e00f403d80bf02fa1d22057c0072a4902760d28fb880f3204c43188ba80831d4c4138b10802733bc2bc4003815e001c08b9101032e02bc04e8469015e010400190fb00263c64bd687490ee21d340778063000e0e6488285990b42081c83982c901120704402404180763fe4084809c802705b4057400f873213bc3bd880b2825000e057803b1ff201047dc924721fa01e4880801301d60674839816d1e324c7c001874902b2410c23a800f2209010602c800725be55341e580af07e20eac8228041220211ec2d3849c8083001c02c92df07960fc425f803b1ff202c478c803d0336491c87e841f01de01ec3a592cb008204b2058c059000e48ba057c03b01ce3ee4058804d016e02bc0df90fa815f03cc0cd80b707a2120c0899073015e44140e2803b1ff2042c88193d50ed61df4825817e81e7039c7dc80b1009a001c96f40b781ce3ee4058804d000e4b7c0579105220643f427380b100763fe408990730216) (q (ReplayFast.packedGroup 6 0x13bc7b543238c6a0fca180c37518f90bfe1128bda85ef0fcc285960d07e50bae7668ec904be09647f542e3946a3d1216bc2fb17d10b5618c969306ee568c1298b4c85a316e47f68a850fc62cfa164ce2b0962384a15bc319261a24f2159c36d20f50abe36482a7a4ee223cae78bb30dbd0a5e2d992bf045218dc77a429182520916114832b048a2a443e6428d8a86159cb3342418cd6153430e41c58a121f9a0dfc55f246d05e65b281a316122c6c0df8a7102f22dc42a786b917020fcc5418b5283772dfc59681b9963605e45b881b9024a09047f941a3963606e409281c5037204940bc8b710f9a20bc0d1828d16b9068e0d187cf0f9a2c6c0df8a7102f22dc42a786b9014e2dfc14893bd03761c22148c2370e5205e45b8885506d219d4bcd83f316d62d2473b8b80834706e409281bf14e205e45b8854f0f9a1e3c0d181750352215411b836916a60a4414b845d0b1a158c47b8b6b0ace2e0214bcb53043e49dc58d81bf14e205e45b8854f0d72246c81a896f16d6027459a42918372016c10f817916e206fc538854f16364ef411c896f24d22cd211bc23727520a4411b817916e206fc5388b3b1636153c0dc812506ca0a5c9c18317165a0c9c9dd87cd05ea1e3caec8e62852f05fc9de429196362cec0dc8125166a4c4c3e387ed072e0dcc596423782f22dc458d81bf14e2153c0dc8125046e532459a4237963606fc53881b9024a05e45b88b3b0a9e58ac0d480972c5205d411b8b0906ca09fca5a823d06ba0c5c10f96da846f06fc538809b16a506fe5c081bf277a2ddc37e817905c62d4c0dc812516361ae4946889f0d3620bc11b8290837f2e0437e817905c606e40928b1b052e4ea40df4297852e00a459a429782f20b8c0dc812516361c0418d81ed16764c4c94687c5277a4ea49818b810d1206c2148c13516b906e614881b905660a5cb4c8b7e852f0a445968b1b052e41dc047429196ca06e415382b305220adc1578b6a856f0d9c2b084b3295606247fe9658855f2cec0bc8b71055e2cb2148cb1b02f22dc415382b30372158435c84e520b2355c27b8b6b0d5e1bfc5b28291107d0ace0bc82b316fe2c6c5b88b2d014e087c120946a856729c41598b1b02f22dc42a782a703721ae45b285191246530c35386a90d4a2e040a38b6b09be12c45a982910e2a080cb94907885672cb40bc8b7103722cec28c94c316d62d94157c56511fa2e02153c1b9054e2dfc157962d16d50abe0bc8b7103720a9c5bf8b650aca147c1578b530a320fcc24d84910af24792157c3f302f22dc427f8b64854f2cd414b817905c61c0458d8b2d2b5251ac0d593bc852f05e46bf4291a77a0e049d4428d91222d920e2c93d165906e65ae8b6507e605e45b88b8104762d4a0bccb81163607ec59d8b2d038a2dac5b2857103de29c42a48179166a0ddc35c96932aba06e4ad1417f9f5205fa097c727025d012e367804a850f128c5df427393e22d0211dc3db13f106f61b681bc846f15441c842238a8a5102110c5b716b5087601f8c6a840f23fc90542038dfa1d1a0efc1710ba10766281843a81b3154c06c41458ce605120e9c551046d073e5508f8882f307bc53881c516d6152459681fb167605e41b98b65096214942b88b80838b2c6c5c08b2d03de29c40fd8b3b038a2d740e5c12928a507165c08b2d03f62cec4a5812528a5070e1ed83f2837f57bc59641bb8dfa2e020dcc2f5043e0a5c2bd8b088367192c2f741af86ea182a0d5c21f00c1068618f8c90833305e442694ba832f0d9434a4191977e486a0c1c0e1089905fe04e887082fb3e545c0414f9e5e1bc479e41438f8e4afa0a0c57903a60c8a097c72913c904b672e812b9d4a1064751409981320fca093c81707e501be03794d90fad047e3258b92823b5bac9cd4117896652da08ac02d00363e941194113822611c423c91ce8227472c23991de82230f6c6c14107adca17b2079c3db074d03be1b0836e81d34eac98e40e78d965682072d0ab219902fe2aa866f0f2502ee0bc8b42816f2e145878af704562ca2058ce1d16f62fc41128c64815f284cb98407f89f21bf435b95a680f3301c11f8b1a807f31b403f803f016201e40308b99088207bc05d407998da02bc62a803f017e149c33b80b718da01e462180af18aa15141ec9719189d02fe2208c6d0162303c057803f0d7a01fc05d96d1036230742d6865d187e18c457e9654817731b40588c0f015e315403c8c43152605e4a4088470fc2221c60340b1815e315401f85b90162005476394910cee31b492d80b7a74e5b2493c407f807e16e433880af18aa01e46218c5b194a01fca5240af80f200fc35e8671015e02c41b49411194a316c6368c43187215448788c4f0d861544b8c856908ae49c2058cc4f033e31b437e807911ba310a057cc6d0dfa01e46218c390aa202bc0cf927c815f31b401f806112be027460780af183a01e4621856328ca28ca057cc4f18da30744af803f00c202746078375045e08c455f86c300f2310c27e94830dc22c9462d888d0cee50143ed91c32e6d02762dc8015045e08c4be6844b006d00fe03c8c4318c2313c27e95d3111a20ac01f8c3880ff12ac345407987e601e40838c5a80f707bc0bb4079ad9a31b403c8c5500f60184a5781fb180e257c60e8e2106ee19c42dc867725ae1984b67856304da083401b893326c6) (ReplayFast.packedGroup 6 0xeac3f487848757158c0bb85c907564a544558bc08757153431f869081030efc0408bca838b07141d591d10479071613f867321522e6c5a786628103050c35f81770ac20acc3ec8080837b1aac25b84b3096a0ec443981bd006d050e90581431bd207146b283c11b5507160a18de92d46482c2e4866b0f0a18fc0e2414382860f2c0a18507078a05dc3ec83bf0b920f446b59295177232541bb8a8f1de10f460a18507078a482c0bb87d9077e18fc3f283df0dc61a5c25587e7111a225c334885d0fb61fd42ec821f195236d45e58a8f06da4544679414387a2357c651850b23fa22346518c3102862d2a1e8c3d70c7e0f421ebc5c90f090f469058690878b482c3ec83c51a7a1f641e58d1f078234c21e5c5c909e218fc3c243c58fb21b6c282920b1a6634ec6f48d250cd618fc3f343c18c7e1292015c367096648340c4802b14ca44521dfc7d90db60a242e4803c852718044f540938126025406980d505250ef67d48675175a4e4c01b43bb9c6e08fc66343b9a6960b1a1d8c0350ce6171c1d843b381260e621d8c27d07310e9e26c887c874747148f5842b1efd0e86192821c8733198437286648723007402f94af1aae064a1c6ca6717d9014e272805323450dae64086d51c31090e121945881cb0ce4072434384163ae219fc4ef20b904ee09d83f285ff126c37c42c98bba35ba13acb9f07e50816bb38a09057d01e603c8c6683cf19ac66641d384a239ac1768f9282f71794327404182820104626414184520bfa09dc87d256a10c208dc35100ad039609d811b01ca0814394902924760504630934f275e074c1f980790bce0ff419f815f1ff505060a0811b03f630e408d8c6d18b61bf407285b30e521bdc91d86310d4a1aa4814854d02f205ec3a18b90828304ec08d8141180e303c0e98c6103f631b437e8c5b04ea22bc53a8c3883a7046c0729029269e4ebc00c83f300f230ec0fd849b1159050608d81d303ce05040fd8c5a828304ec08d8205180e050463641e782361ca491d969903f6301c6368a93181e318462d83430bce536462a41d38276046c35a81d32d3207ec6038c6d1526303c62d854f045a1eaa0e9c0e50b6604ec08d82050e5248ec3188c430952074c61c4141981e45e4621413b989e046e07282050e521bdc35486a72052046c0a0817900ae09441a8824d05da093c72a871906d6007c01881e701c25d2409d81fb0f5e46f40a3900c853b13ec1f9414183f6046c6578729196e335c0a082050dee1a9c16494ed198d046e0a087290dee1a9c1f994df29b215e40a3811b09360a741c6842f084e3dd21c6d1bb086a3d8214ed4df29b240ea0a0c3910282333414e8c3b03f640a495a838c8283039410287290dee1a9c8148c3b02f208fc0008351049a27c41278a090e320dac1b1803101ba00ec59c974903f646f40a08147219a450c12f8f48872b524463e439187b2039410281791af208a4af2438d89364c2219fc97b266a10bc2119116861f103420780352789046e0af84e081cb40a40fd8e37205208140fd811b1c960394708856909fe402c8c88eb328123e7497940e58e5240a4102833f0236039472586f70d4a1aa43538c9d1b060e341b8837b061e33aa1c6c72313b222bc6ba87c72c8e2d1a187c3631caa0ef416f8101061e0ed406440e58e521bdc35381fb02360b2419f8205205248ec0728289046a0e346698e4301620c643368e7525190e3637e82890c6223146658b75009a0e1c6e142c98a82137490540e582f240a466881fb067e081439486f70d821a943549029072208a4ad7950f115e1f1498180e51c722f9c0bd8d0d06f64fe4136903d1fd905ee763949127b2522a072c33f07221ca411482052a1e1f3441795af115e046c0fd86f70d521a9c8148395112203945fa8df506d25a3c27094d915de05ec1648e2b27062ad468b40e5867e0e4411482052b5e22bca8787cd105e0e54448811b03f640a43918a1b04ea0dc41cc823517aa0e3407243998e521bdc81486a9291634521cac11b03f60cfc39486f70d5240a47098bdd06fe0e5443f817b29b2156c6eb8daf137a2b621cac37106f6522c6804391a05239021c6d4d90af1046e0fd90291c6e1ca491d90290c9e179c08d833f1c222fcc5be83f309fe0894865411b871a046c1c88ddd03da2da21c8c11b071a30ec4d18cf482370e34394923b06d230ec814835103f6179c0bc811b24d633d208dc3910af205ec08d43918e52125c598438d8e520da481481fb040a0e341c887688237046c86682551e910e462ac84db0af205ec806438d8e5248ec814864e870f19bc5f943799c26334c6fa8aef1b3612a42a984fb2bc10d8675489fc867f40a46334205a052081419f8c6686ab2bbc0948df4867f07b41029029287640a41028df30e521bdc35381252d6e08148148aed040a40a472581250e521bdc35384e1040a40a43ce94c302f615e426f87152d6e0cfc3528dc91c6e38a41a18d151d963b1c5f983a91fa50816394902924760d54251825105da0934504801f006208148534355867e00041a9c23f02f10d461768a0907790d2611f93af00010cfe60381ed067e04a4551433f995e1ca437b86a7024a137c38a94c30f3a1384b5b8c0719ae1a943549029198e15e435c8cb71546262c6548147197e3b2c53980e1019e31f4a3b87b31fa62e8a19eceef1ef2))) (q (ReplayFast.packedGroup 6 0x23449283d1125d04ce0a280c30056089c44788410f8e1edc35980870116018405385612a6204cc20588a7124a41c4497413386ce021482c8189241a04e40999115201200da0a2c0c3035600ac113888f0f6e0e4c3598085010e022c0a28061014e15841b38a45114e24943359035125e06249068a3b200644547df927e828b1f1c3db821f2b9e25a41eb892081871f1c11381ab00560e4c04280c3151e029c10f94af064a0c5ca5a948b031e2d3c4d740c3835600ac11388970fea1f1c20d821f0186029c35783170d5a0c9c0a2861488371f1c1c0888f10820c94ae7869b081627bc01586b30cd640d44bb440b811202344f383d114450e06438821f064a0c5c11bc17f0701089e113823713ad0ffe3838528846f089c11b808d01122104a4087db0f1606ac1c9808713be252453789a513262a3c46743e993be2a3c14dc99314de252211bc3e9046e249410f87b7035600ac36d808701160a6c17d81ba87d329143db81ab010e022c49288a7130623ca11bc0610055089e0158227046e0fa40308a4487d31f1c3db821f07ae0f9648f95cf124108de046808910820f94a4087db07ce087c11b43e783560e4c0158061014e288c547837e846f1f6c3e3878b07ce573c5378237130200a44b143e790821f6c0d580850116255c49d806d23f2027449f43e58f8e00ac4fd8061043e0f7e4a695cf12d90f5e043808b136d089e445920910321f6c3db81ab0056021c045866b075605dc4b68a0323f253dc4ca8677078a24a414f8227120d0f160d583930ce609fc4ee8a8f07890f462a38528835700ac0d583c182f2290436f83bf8c8a0fca137c02b0d921b1c4b941ab937206ac13743ab811a021c33594be86ff255c537899a84df00ac3ec8a44835722343e381aa846f022404388c3134a25b20d5c95d131206ac015406d8112023403641db8fb6022404581db127609bc49f41db8fb629bc3e3802b12c606ae0d595ce834f09fc168406d929a52044a9402b80da26e40d3802b126d069e0d3806d046d069e0d3822512b9069e17d808701160a6c3dc87f1266d06661128178828729bc088402b828600ac47681db1456022404680870781050e1df8a370286294c1bf8089011a021c04583ab0a920f5c1ef83d1297606643ef84a70f1e069c092879d14010f4652987270d760f4483d855d13e50f7e1d58089011a021ca4088470f2226944ae43d7811202342958845116a15c4258854901160664560969f1b6e0dc433b89dd12c50f461b2899687971b5c3258a42878b442c9c843bf86fe076c044808d010e0efc51583c18ece12c450e43bf81120234a42878925063b641d5ca2703b7295c03689b903b61bf4044808b06fe153ca4287890f224c0ca5d89ef070626840bf8a4487071ad4644437f805623a20edc67314a61aec015806d0112021c0ed88c713661c9c2ab9499131a250453787df0f1e26944d594d7024a26a42aa81a683b719cc37e8a530056076c1b2817f0476278c517866b11be155435a8089011a021c440870910361e4423081a707b20f8409290591bd108ee2ab950683b72684044808b29761f7c3c7895d14a600ac044808711d228dc4d28a0129ae26240928d52828701b44dc402b80da07bc4dc8143005628fc498897d18b60ddc18c8d13121d00ae0a189b9005608ec497897712a6076c18c8d13121508ee4c48a5706ee02240468ed925325bf20edc97706ee28aa015c1db028626e4042802b241624dc52b898912ba27bc35c866f1199076e044808b03b6295c4dc89a126621b3450b41db946e295c2b48a16838b104c1f94143828602240468a371372295c5138ed90ace211445a8ac11311050e51b8a57137202240458a8f134252ec1ba8a170fc21ce2088ca63127502ce08f85da80db01b452980ad8a360392040c67304fe0e0a036ca3700da294c04080e50a3227dc4e38a05145608ec4ef408181ca146490580b3067213dc3948089011a02b404089f3022237aa040c0e50a320204420885109ee050ca638a028287159425880e50a3202044238791108620dc41684f7011202340438deb134a0f640a18a49254e07b4465414392060fcc516966513cd02b60408843106e20b44a88945129a12c42b28a2d16f2255c5678a4881030224046948123ee27ca036c089010e294c35d872901ca01b462d85191416272c9058de90166135c46f89e3134a4a24b32406d81021ca435d80ad00da572426b814311da233c46c823b1195050e2ad855911a502b61b180e509ee1ca42a780b32f3602b435c81431406275c4f989c114d62a0c335892902fe27ea0a1c54f01ca13dc0448087025226943c6882d099e2244088c11113b502b64b0894d1292254411d894481031ca435d8a3713422574537831b0fba49dc0408a010ab20dfc49b963d123102062a58089010e25740598a6f09ae1f7c474878f134901b6059854d13dd009e2e486db0fb205dc0a1808107560db4b2681bd2c425db49f281c503b618fc013854d0d21009e2e486db0fb20eac0a1817706da59340de962127ca5db40e281db0c7e020433583d9015a19ccb248d0d0dbe223444b885d0fb61fd4013821f00da35248a88cc480db02042e486db0fb20eac0a186bf02ee0db4b2681bd2c424f94bb681c503b618fcb2486df111a21744fa85b100da23aa1d5c3bf17d202041df81430b92) (q (ReplayFast.packedGroup 6 0x20c35e87130e2205e413083f51c9d099613282fc82570ffc0954413aece0afa047c6bd0d761964047803c825704ac04186bd0d761afc20986551d2639ec12f8415078e3a8a20ac6bd0d7e0fba209c6bd0d7604b632a8e5c825704ac096440b8106097412d8e528807020c35e87130e220fd6105976707d3324411a412d87e65edc09686bd08fa0c1643b92568257017c35e86bf07e90316132817881070ffc35e86bb0caa020c06283051cb9020e06286a10d3e04acbdb963b1cba0084041412b82561af435d95290ca23a941f48481245504ae06283f30d7a1aec0958651163a397407e9463245e3a8c010840d1d4a105475781711d3904aebdb80c50d7a1a8434f86bb0c4e57b40958f8d1cb904ae07e922f00421ef2062c12b1dca5edc095924700e60fcc35e86bb0d7e0fbc218851d0b0a3e347538ead018a3a8a095c3f30d7a1afcbdb83ef00e6100c095412d825a100e2018a0f1cb1100e20b84251cad0ffe35e86bb1f190fa61f986bd0d7e3ab420983ef1d450bf635d81ba85f309e4b75937e8187157c06141c18aba051208dc5f50235069e1b28029034d06ae1b281a6821b08fcb008885076a0b5498581c105560be417e8679021a06aa1f3c1b518b50f96923886b0b7e200a1efcbaf27010f5e18690b2856b19c42dc86db00c2194c15a43d1863e40220edc50903b50f160b8801a878751ac9ef88be876b23d43818296801f1bfca5640079c92274c24d8653000e003a1d8c51d0df10eaeaa7808a874322343e3808b8db6022a1c5c481273d0e0600d8a4e83cf26eca3581e7194d022e045803e86ff0c5c1d043799462530a1aac9871ae50c1e55d8e11060e40da0e4c5191399001e00385f90bee44720d5c1c903550d3633a85b904fe2734a03434586ee4daa193d63529f24cda184c35506f10c1e6a7873086071bb43778f7a81870d9ca83401d8456030a001c01d00050b96abd838a85bb108c1f942b5820e4d12157c51d2609036e40b80db25e50a6e44687c7051f4c44919426f8d5e0c5c49384e2844f15c45b34219846a029a102c6bd0689076e2858de883830b5498584ed11e9003600682dc802f003400b41b9801a1cea0d5c00d25d5064e0068302831f45d42f390c882bb45ec958918282ab1f8c58084812ef23bca0a7c9f10409051654d8aa709bd050e7c38d5a82731104111413388060f7452f41118a320392085c5670ae232ca07fcacf0e165da2061c66d0bad02f6b938129099502d65dd915681573dac3788f6e81532d7c6a240a382520ada043c3f90a4d01160a78f38803b007412c82652259007687a9160803703ec9179461009e45ec8078045232e006c8c1801d02da464a00ec2191e4d006e0229197245e013c00e9461034a05b400d917b201e464c2628fd502aa4154ba2877310264b2c76a908d039a064c923851f230e11541e184710885006e91780210036495a022d22f004201149ff9182808b51848bd80ab231a011403ec41507e5011607f9192803748bc027900f28c245ec0d28fd50336006c846810b02da05540f791931f6e415426293d503820d343b5851f0ee227848cb8e971ad9006e0cd80e1245e013c807946122f64bbc8678039003606947ea80a9230602ac8c6808708f6465c8c3845500fa1d640518045051225e48a2407da5ee1dd448e919302ba01f482a40aba8c207148bd40a988ca45ec7ea848308fa461c8c6932707863bac3aa87f7088902761dc8f16811b24b43948369013a0d44046809d015224b449586a506120c1c1da82b5000902a61b48729125a0d445238178813b05b4072408d92ce05e2045c4c307410226836832a810f11fc1474085950e22f2036c6b7281d010e37e8ab0805715b433c9278801b003447c802b0372003652b802b0356010c44689890d8a29242df800d115e1fb4a7b80ab0cee524449b400d9342257404581ab131247e43ee927700564a84021888d0d921b7c3e9971b04b602d400680bd00da56c4aeb93e080db022c01581ab131247e43ee82af0086223436486df25421f4cb8d825b1221010e036821f0272021411e857b031e030c01580a7015209bc37084f703560e4c54783b105ea0d9413f83c50cee0b9454e86ad002a226c4b68043140502163ed81ab01120214088893e810b01b410f818f0272030c3ed87c700560214537899512c61b248fe893d0dbe13dc092940d06fe05dc0de96b680db021c09c87c7005606ac1c9836500da24ec4b48381064a260418b97bf0b6a18ca036c7c700da0f7c09c8673018600ac36495cf0dbe18c4046817712ae16e40bf96f510e5023609c88410265021e3ed87c7035602240a1814480db063c09c88190f1606ac1c980850112021c036808d151e02740ed83ab12ae269447141db8112021c4a489a5119d023640c87db03b60dfc1d5829a80db02340448841290212fc3e3806d2b9e25da0c7c08d01122104a40813910321f6c0d583930056029c1f383ab07d104e609c818f126e25741158a44831f04e43db80870116063c14f866d148904e63db802b00c2087c09c418f8f8e0f920a2c93f2b9e258a09cc1ab010e022c49b967d02f104ce0d5839301120234547894912a2254c2a394ce818725743ed8a6f1342089c42087c70f6e022404680870116030c0a28133043e0cac19281250d36416409c83d7053e0ffc4ef41398112) (ReplayFast.packedGroup 6 0x4d48588d2b03de05bc8c68967169107de01381c90bce0fb42b08135216219c42dc8fa900620834107822f251e5cdc1cc8d67090e1b6c36c828118e9079e0ee8816828f051c1db41dda3724d3a0e4c061004d068e98b85f30dbd05de28495db1b19048eb1a817881e7014419d881680f7009c1f984f70346048a032d48d246a1b2465882991955011e113817c804f011c03d8026808f011c6a8804700ca05dc6664065999a03cc0328e4681e707bc17b406583fe529467040478f2e01943ec83f3008e07b4053821f01e6142c1328cc281e7029c10f87d901e651ac66740f38dfa029c10f87d915c61acca52888d03ce21d2023c1f500721cac1b480650fb20fcc339867f20f6504402380a9043e03cc36181c915a2529c56241c980721cac1b4907b008e087c33f80650fb21b6c1f981c9195a3e34bde41c98a1222e2079caeb1be2371c28480f283473234030418b8c8a05e20bfc16b07e605560bc86450035048e9789273084210e47a140078152004c0034117af861de206bc03913da3ea435386af097614d4564928e800f19c4003821b2e6e27b42dc891526aa0fcc0aa87e325de293a003c671022e001c38685b9020e24547e28778800f00e433881170b721c34003853713da245429c87fd03461b62012c9ed0ce216e409e400793da51e400384490549001e2dc8671022e2454935803100663ea49aa89ed000e1aa40128122800f00e4386891524d616e401889c50ce2045c06b85330e1e4d540d18cb909be16542cb817f000e197434382d101ba2bd20bfc5b90ce224549aa83f30c720e0206bc5270d02501a009c0a901ae05fc7d485b90ce2041cb778abf03461c3448a80130066062c9ff82bb0a6d062e06b8fa90b7219c408396ef157e27b448a81a302fe004c019812d24d618a43518683004a062c091cb6107e6160475981dd02464bbc1d3418b8ce23ea42dc810701ae5bbc55f8915034605fc009926b006604b4386853903164c840e481f70e5907267d48b60804b1c3c386849b0392169cb8189a680272afc38680371f8a239401c90f707920fcc387870d19be009400981c928220e0499e8b210c8a31fa06bc70f13da16e433881071f5208ecb7a947901ae00dc9a28e3506b20a041d68a9c81af27b43388b3304761124a3c81a3248e0b2c18a85ab01ae5d2218ad45b29850b2e1f9870f11ee07249d094c302be21f2012c70d271e1cac012423b8e1e1c342dc867113da045c4e68527280e14dc29e8b330d060d5c2cf839e839300e42c9901e825b19c4143812c83471c3c338823b0e1a16e433881a32486072436b8671022e3394009853683470fcc48a89ed0ce216e49aa849b03464bbc43e85190ce216e4a5b82ca834716e43388107122a27b406680cf0fc62a1438b96cf041a068c1f842cb939a1de20d1c44b1f5219c42dc81c906f102a60d18d45197e38bc05481ef028e23f2155c31906ee5b62145cd1302f109c611282fb0d720c5491041838b7219c41cc952103062e620d1c1ed0151061e19d8dd2821b13e43d040a9815232fa05ec3770e8102a67178c5501520b2c35c8377158e23ea054c10d017a02a46a28e2f18aa32fc5f18b0302f10436138828b021a1c9c716410d84e238b40c380390516146c08682cb0cd252642ae811f197e37847178c5515c2068c7148129037708fc155410d817a35141388e2d068a3154717810d034619a47128cbf1a0e130c714822906e61b3c5fe8a7d0b7e06ea086ce2f03461c0c7128cbf045204321a2c28b0a36047c7178c55197e341c26181a31c521b3c1b982fd847e191a0e0c51703810b2e05e8d44851738bc65f80bd1a8a31540bc814705a902f605e8e2d04e33154053821f197e0996bde8243877e05e205ec0e50a36315405e82431c0632fc82d8ae0848704446f040bd8222482c1f98c5b15be32f46f480bd1bf9085635a866b070648848f4924d0e8a1a649ee4177842a05dc6a842158486185c10a803e8487090c4ba87ef111e47f43f583770db62b344cc831929e9090e36486df03ff0d1444b41bb84da198433b94711e561c82096d7672f4d00e6096816b007104b635e86bb13a104ae21383f2811f37bc041c12915d100e635d81bb048600e409586bd0d76023c132812d0e22020c38986bd046a32440ff887704b23a1c73e82cb05120a2c74297ad0e921ea4138428b8d7a1afc69f426581061af401c86bb1cfe102c32a8e92848704ac04186bd048608d41069347051251bc02f82651d1e394c734828b1d15099617e8243041a51bc02f86bd046a0a249a380390256099412c8e871cca3a14145c459085633ea132c2fd0d7a00e435d812d9ca2102c096424380721aec0dd808f811e090c72782591cd9090e12f8ff6811f020c7298e7104aa39fa01cc0830d7a1c4c35d87110072193458e82511cba3a4c04782431cf60afc12f8b088487020c35e87130e22082c1f4408f8d7a0a2411a80831d2639ec1458e888073023c01c82650c3239740bc825f080639ea047c2650256023c30997c107e5023e35e86a10d3e1aec32a86248073099409580830e261c447498e8f0c323a3401c8413010604ac1328e930c323a347478039011e39c201cc0830d7a1aec1ff8d4d068608d474580391cd20a24121426581061af4389871107ea020c1328e530d7639c413181ba87ff017c6a6426584ca))))) (q (q (q (ReplayFast.packedGroup 6 0x372472583870f05022e10f8039011502fe36d801b00c2087c186803907124ebc0bc833b000200fc05f81a32272096cbde80e8834700e400d8acb2f7a264463e40bf861a0e240be91390e7a08fc66b40a7aece0934176979c8073009c024836700361b6c33885b9005200e415a8653150a5cdc08382f11bb5012600980490ce6006c01381ab014e087c01f81a31ed202fa0d1c01b2cba012433980270356029c10f803f051e068c3e788b9112e13f455e86de83933f349328ab70ba9068e02486730036009c0d580a7043e00fc90f89bf111a3ebc67c40bf853626fa04ec1a527560272024c03f0432006cb2e8049017e3f32024c01b2cba05e402482252f7a335c05fc6fd02f20124112801b0d66068cbde82a71ed202fc84e41a380362edc5518ca927be5d3a024c01b014e087c6d0804883174f7caaf939682ff2fcc17d8d5481d32e8c17d8c8e81af18ec11f93390d89006e00d802680f719cc2df82792dd61a14179406b960e04a42c740658db61e5c01e4039a566018200dc1790db60fcc00986450036076c03d83f30026006c33885bf0db600e4083849b0a3a05fc7b14039a372006c0e480390936179c0bc83f30c8a004c0ed86e3111a1f1c10f86db0a3a0abc07481a505cd00e60e492b328f2179c00d817907e619142df803900ca5cdc308860f280e126c00983f303b61b8c446920b0db6087c7d480d706c6062c357806b0761035e17283c3056501960e4934500a2006c2f391b907e6004c36d82ae8073072410f801300360fcc0ed920b05ca05e432280a90dfe019200dc1fb02f20fcc322812d0ce216fc36d833b056200e400d89671e9633f421a918c8073004c1f981790c8a0ac428481a311261e9444687c709ee1b6c19d81c9043e16fc2f3803901ae5cdc30892f925e609ac0d282e716e5035e00983f302f2191428481a3111a1f1c27b86db0676087c9a382e7268a014406b42e79cc6022a01cc5e707e619c418682a3007218b4a0342b182f20fcc32286db00f70cec03d821c80730c3415896eb130a00e2172c3c3033d0afe5458ad2837b12cc25a86ab0ce60ecc0de411d8ce60afc08e82c485a3416405442cb8a6e02a215dc8f7015106be90481ae85671acc43a878322690a966388aae8227478c2378112853312c450d8db7115e05d4420834f17350a0637e85430ace172c44e868d250621ea13dc6b9113909be26a8ddc80df0fcc393851b0aba2024782888900dd09965ca8b1f1812307c3d38c6884770fcc1ed8dce844f0d043ce4217972204a45eb42119dee14847ad41ff8e2a251a0c9c37d01da064a06dc409216d00e601c80da83ef00e415941e7807241ea0eec0392115076601c82e6839f00e490a4009807200220c5c0392bbd01ae01c806a82ef00e450f41698072085a0aec03920fd055601c83ce828f00e41084117807248c208ac0390e35042e01c86b081e70e241838c0513ca1cf42b288e680f70724646807b2326035e1f980270392179c0ee92f280f7004c0e4821f00f651ac657407b804e01ec0ee8027039201ec2f383f3102e16a436d80130a3901ee01385b900f6004c1f980d7020e0f640bb80a927ce293c935965f093616542ab81d881af0fcc2f5927502ba16ec2db944680f719c401340718e6e02a2009c013191a0722012c035005e2a52009c0270392073c01280710026087c1f9818b00f60e844df407b87e6062c01381c9039e00940388013043e04b403d86c1075501ee2f383eb0bc258ea009c0391f52179c1f585e10bd20d8c88a8237268a4a3c9e983992e6e395429780d70a3e5e6c1ce8013022d01c603d849b004e072401285e707d61b6c1f9810b00e2051c0798114828f009c36d849b0392179c2f085e907e64d5408a40718db6179c1f5901d00e2045619d8a4e8217009c03d849b039200942f383eb0bc217a41f9887d26aa03cc67293e881e7495c30f84830a4d01ee01381c9004a179c1f585e10bd2073c36d83f30a2e07ec07983af03160cec92b807b2325009601c81cf0392009c1f980250aba145c26e94d90d4e1aac35784b516da1794079cfa90732083454a4025893603cc24d8027274e072410f86db07e600942dd8a410dbe22343e3810b2ed6194c08a8559028e00e436d8653004e4e9c52086df111a1f1c25a81c9043e0dfc9284115807216ecbb584b5005e00d424d83f309c605140b4881724a209bc10e410b804a4acc0e4402580721b6c24d8027039e00940e483f302aa042c1178115028e103492b85b701aa5dac54d8b1500e249420a3c579028d04561b481311462493c08a92571272117a0aac03907e612cca6c905905ca08440b4820f0db2205c92892748217009c9d38a410dbe22343e3849b0392087c1f980a90c4615e437f827b021605541d141cf804a072410f802707e60fb411894af00b64e9c48080a90c46126c37f8a410af209ec36f888d0f8e042c48a815583ba0eda085c0a91892573c08540f3804e1b6c1f9833b03ce2452012c1c9004e1b6c1f985611f5216e433881ef026a126c8588025122a073c82c81dd07324d140f680f2804b009c2b0813521623ea40e483f307da179c0fb8d2b004a05c40aa4025804e07240f783ed03ee089c2f3849b07e600940c581fe804b179c0968024844f158409a90b11f5219c42dc96eb2256548ca039737090e31d20ffcfa90ac2) (ReplayFast.packedGroup 6 0x2774854848706ca0d743398093014a02bc0c692df0042412a057c27f13ba42a424383650ce602bc58640a584fe3e4c190836506ba029485440cb84fe19cc0498365027a1ab41908665032e0d7411e82f7014b032c05292cf05d30e6488a423d8d5a0c7c3578365047a398c17c831301960dcc11c419784fe04f43568fed1d8e5b149ec80af05ee4cbc731413d84fe19cc1b281972916289406696bf0585019603282e90071019633a8365012609fca0397cd027a0cec5d68399004a218c032849b0562462a174c0d7097e087401482b50346514c0154189831202a2159c3190d9e191a150c1cd259d0a6e1c4826b22cd0a36018831f24d208340eb92ce850742f41d78f0283e7270c7cd80b103e602da140cf710a423dd210cc3af1e85081e7ef83cd1d8907960f28ebf075e3f720f2c29505ba3b0a0c2c185212e0ebc77c4185852a06120f1cfb311aa0ebc73041cfa2ea3d141e7917c83631ae4013819303160a840fd829a83171bf406b40d181a219c400840bb830602ec01c418585ba3bea09ec5b9023904e60c281930cd6004c2dc813d0e2a00442b08387043a0abc06b8039034600fc0d88375063609b49fc87250fbe19dc42281390cbd06162af8561070e06142a08c45027a03a437f9292830b157c1c386ff0a821584622889d250604f40c980390446113c6b695f6827b157c0328386818f47c409e4081805606140bc401182f200a415780c7002200e42a286ff010200ac0c2c04d0439004610e801103320202008c081056607b4063801101c7151c0c9401180221cb406386ff01c604945cb821c81c7004406380d10052024c2b083672762038c9da81850b72073a071c3ed0b563eda068c081043a00ac0bc96350f9a20bc93b87cf03c6038c0c580810052004c33686b50392106c1be87090b061bf410c80d10091078e07180e88317062c9054095812a0e7a0c5c0290316081c06841cf806e0a148538665022b121c82540e38052105a06ac3930b5d03461b38189003629942b0836703120a041e88bbd2769031e0c4838701c6025406380d101a6035444c83a1039e15fa071c367070e045407181e305061abc1ad835f05d20792141c3870b3e02a20f1c1cf06ce0e1c06f839301521abca6d40e386ce0e1c08a81e301c60e741d0839f091a4f220f1c36705060d7c1ae86ad2f89038e39681e301c50a061c88399073d0206013802983de00a41c3818906ce09fc5cd81f706ba02541ce80810e5900a606b86fd0052004c35a8367050209fca5a835d0d5a0dc4a4880e9054e19dc146428181d208742a180d702ea1bf401482a70502277433b841e850300a415380d702ea004c35a83710501107e38f827a883310648c243a183120e1c1d0429981d25cc414c80d6883b12a42664177870205da20dc7f3017d10668c5852121110a1e011841907d618c414386d70c62495c90d80e102b9106626a84d116310a1e36b9591288a16dc35182870e1658fc085441783ea00f220ac3830595104e1d3894e88172c9c31b8cb48807006c1c184de87ff19240b0905087eb0fd41fec323076e2ca21facb2b0766332a1f9c3b702f1096e1e6918c811711ec825406584b601942b2808a8317150c2a3818a87d30ab416e896a87bb10f41f943db883a0fca1e7c41907e50f3620f83f2879310ac1f9407580ea0fca03bc07707e50f0e21283f2878310cc1f943bf88420fca1dbc63d07e50ece32183f2876310a41f943af886a0fca1d6c43907e50eae1fe83f2874f13fc1f943a38a3e12f2054c53901510e8629d80a8873f14f4054439d889202a20c6c18d01510e6622580a8872715d40544189831202a21c8c4b901510e1e2ad80a88707156405443818aae02a21bfc5e71711069e33881a686fb1ad483842f98ce60be21bcc6d325150dce02d8390815f2344057434f89f20d3a137c3cd04dd00960108024825b04b49d7436b8ce6024a03fc54b00fd0d5e1b28b2e869f152c2e141878536061a1a5c1930aaa060a1a2c3dd07e50c56355834a860f18646c842f79a5e203a14cc677053106861b281a08027004c72242f380260daa173c01314c10b960098b44859f004c72442b580264962159c01314710ac600989d2855f004c9ce42a78026343a151c0131a390a6e0098f9084f3004c6c0426b802631fa12dc0132c35090e0098a548433004c52d41db8026143a0e4c0131c29068e0098d588327004c6e6418b802636fa0c1c01315e104f60098b8281d3004c71d40d78026393205fc0131ba1022e0098e1880cb004c71f406180263362024c0131bf500fe0098d188073004c6fb402b80263352013c01317ed006e25980a8802700fc0098049003600ac01c802700c2087c4c88cf8803700ac00d921e8093009c030821f0072346c98887cf112e0f02015c4bf004e0124030821f0072006c045839311de00fc0e4803900ca009c01f801b2cba018410f828902f226fcab5888d11261f1c3d293111a2a346c4cf8d0d18fa00ac11f928501ae09a41678192811705e405f863b0036009c03089bf111a1f1c04540bf80ca19cc01385b900360124030813d0db60cec00081b1054600e41c481790e7a44e412d865322d90196032801b0db6018401c80bf25661b645408182817f012405f88ef2416090c00d965d007205e407481a3031607c20d1c0390f064d7431040e98036)) (q (ReplayFast.packedGroup 6 0x4e6b52957c826715a471b411987de0f1c8ba4115822a3db208bd257024d04567b385211df1044608a8111038630e208acc4f00220ce408a9301015a126c62d81b522ea4ad48be83ab18cd045600880ad18b60ce407483ef022a06d424d9174822b03a40998406822303a4621410f8766236a079c3f318cd03a6088801081c70044127815d0d565092068c2811df5031e8db85212125030e367831906ee0aac12b8646812b004414389028103004436b864b159e486cbac405d80224aec97080ff131d016e2b48e1080ab372c11f8caa80933cfc8b482dd029a459495a9162808f3cfc862825f2271004e00880c30935003e008870d009248ec1c1855d10c61bcc36b86c10d4a1aa435385610e321c540728013001e17ac24d94cd14f6009ca3c957925de46b47c1815b0fc60a34079400f861a218c37f854103e6406c11a8047001e05f473790c10e1204fc3e783fd2b9e0994632400f861a15040078d431c22102c5b38e6f07a9003e18685410e3212c42b890c11cf2003c96485db02ea0dc41ad805502f1011e18690c3008e438a020c011046a0394186834712d627245b3804121763eb408c8f028093004402e85610aba1c6438a80e50936020400984b509a6012402d408180221c3437b86a70d521a94024811680b7016c486809d1755016e00880e50df207f492b404980221c5438c805d01ca4ba42b0855d0102016c02440818e2a1aac25b84b509a62eb42f8405d802218c41c1855d01ca017443180951a9600440728d43070615742b283a70022039424d808123c9025600883830aba218c07280c709360c3404a816701a247948ad80d7874e2d9a068c5672d35031e2ae8c5b0aba1c3400881791c662fa4663811f0e5e173a04ac179187232a41938bca8103059c69a405d80220e0c2b0855d01ca0174336937318f62ec43358b9d178a29e42b383a70b15017600885c9046a039431883830dfe15742a0805d1c3a126c186817d0bae0f9c85e405d80220e0c2ae88630b9208d407286310dfe150424d81f30bae316c1f395f880ab18dc39e40138022004c024855d0e321c54072805515524f9411c405580221c3438a8719009203942ae80550d521bcc02dc5e71551015638680490aba126c02a816b004d015600886e905910126a6f849b09ba537c270951100aa004438686f70dae057c024405582c21382027c1650275012600880e50df207f420740138022320c2ae87190e2a0084072804909c2013c02d8055002607fc162925705be4d82024c01119061c5402f871900b20b140ff82df01ca4cb2015d1d323ca0b747ba402780221bcc36b813a8027017417f40118056009c0088013037a1e1a009c0110026009c2dc929b0056090c2ae8675004a145c0e08031045e3ac413e83bd0cca1c3c08a839d080610140db82bd2dd643aa015c2b1093600ac19d802b004e012414d40278102025410e8027030606640d8408181020256158849b0056061a040c0110102006c3c3409181220252040c2af01c608740e480810ae2035a040c4b10dfe1ae413d920920f2020450c80d681031104087801280c31ad4384889d23d21f840d7403f8cd604e201ed24702a5004e01f8011002600ac01e85610e5a07da01fc1ef002700ac01e804906960a9c030821d007e004c35a82a30e121e4c93b8baf018d014e1dc805280c300ac0d1403d807a00ae0fd82e700c20ac4074803f01ae072401583a70ec10186040806106d6087435c97310cee16fc00a801101a2203c1a580d7039203a40c9829904060e6415397cd1759020615780d1069602020cbcf4722ee0f3c8bf418d803602120c5c3ab22f904e61a29388810b0e0c0c6406180c204e40fd8675059e194c1f98a7b010905de09d85e70df1054e00d84148273018432989ed256610340fd82cf07e6194c042c49b056247541d581c880c3035c37e81fb163a087400980e902f209040c9403981ba4a92008c0850072004406b86fd00c207d4074807f0391018610e801100c1020606b86fd0102009a042c21d010a04e41a58011056a5324024803e810b087401e8139030600e4008808503162ab2042c139056a00e41a58011010904e60688039034609ac01f821d00221ae40c985510e024de205dc23f0e41004600882ae805304a420e4011802200e40e4821d0052035c3668011009200fc0d18375054e16e410e80bb0a464c4c13687c52cf63fb205dc1ef05c900a6024803f0346035c0a98138802300a4334817701d2064c06b80390e0e00ac0e196750562087418c8f590306004401f837b0f420722014c21d032e00a401f8193054e035c01c80bb11de03a42b381c500560dec6b688c0838b0f6422980190446087c15c4029807212ac0c98029030600ac10e81c301b1065e024803f01ae00e40cb80e9043a0a9c0f780ba832f16140d1868f027309e439681830272079a0c6c447073d04f61d584f2817f093c6c840af8b7208dc1748014814b324410592868127024c1e183db1e89024e12d8f4a80cb01947a083cd22e101960e283c91e8501861a5802b05ca57ba024c2f301265b14014827f0ce60d9416180a50126442c1b8802900ca032c13f80130d6a0d2c3ca821d0d5a3fb41538677030629740248061137a02fa052c0932d8a506c7314093805242a44ee865b0126398c0808e6306ca0be4189409384fe) (q (ReplayFast.packedGroup 6 0x8ec2548af3142220c441587cf10a216242b28387010a3a648ba955107de07c491b86eb000d021600886ef19ae58d495f8bf9246e391a037c0911c7a126c03788630109024671e83a71c2d01be94091e52d360212020c011003a146400783650cea4ba40a2801f045e058a012c0910196021401281410c9e502c008801d02f201040f7851501161574393806f1e0a05dc42f815702c2244c26f80e116ae3f9c127896b05d627240f28185033a2b72020c011003a145404581e9275a244c0bb80e116ae02fa012c011003a0244065864f004a07bc28a808b0aba1c9c0428179204e07a444480d3258a010409b81310d4e1aa496784dd06ae1014082817d02be493a069c011003a157428a872703d21e648138889011605e40b084e506fe42bc082824f1392385a065c0cb012a38f2065c0110a321614048800f0936222409d40b1876e392a04ac3ff00210246008808502f21b5c0488d031c7a218c28c86f30e16385c1d3856523de02540b4409181e60074008864b012202c411a817d061a034c065813d1e060b740a680db2171032e00788888123004432580cb01221bb4b47962f026a07ac25b946119e9032e00e80ca81230d9400781e6810b007407781530122032c04241698766391a042c383003603bc0a9809101e6100c26e81312c220212048c0110a320e0c00d8091028a004400e83830036320cb77822f0c963ac413e97630fc63ada0b1c3652829054e00e80110706006c048817902a605f4186851908061374641813107d600dc01e888902bf004428c815f02a2058a01ed4010079058e0b18f391e6a3b8c2758e1682c700440b182dd078645842f386e902d225aa0b1c01122a60eb48ab85e70dd205a4156415f80223cbc2e6914101160b7489e415381e6100c058823502c200740be83d6827b007411a80b102fa0c3414180d281e7146400840ef8022006cb4740e9803a08d4058817d061a39ca069c01d046a02c40be830d217d022e00792b507a500be1d58e16802b00546364021803a307200ac0110042316c5468015027e0f9c6278569074e104cb87867706e21ffc4ee819f01d10086008801d002a1c9c28a855d0116050401081530fc65d8ca6a82f1091a1a0424f80d300de009c42f85e30c9e179ca8388d707da0af496080ee8043004400a80f30aba145401a802f0042009425a91a309ba58441ec813c82a700440a0851502a6193c828960f04e9054e008801d0aba3ea433897372a0e0c545b08eb1050a0dba0a0c55d111100fe2aa803e811700442ae85150e4e409cbc6808b2ef2054a045c0110aba1454393888903d21e6c813808b09ba5c040b094ef00220074393864f080a42bc0828c4f0bce442c1278d910ae2414c587408b80221a9c25a86f30116193c1c58526827b00744dd8015027e313c603813d183630dc4d68c5f06ee1ad496489d50ac6054a09ec9bb18c21bf42d98c390aaa47a2088c01d1a8625d46014015802a0444008864b0dae19a448181910735044600880150dae192c68180e98a3203a2020ca290021005600889bb0dae146400780e90e4e17fc0889771215e077c3cc811b2eda315c9f283a501f210242e092e10c5e12040bc8041080a244c00a818c823705844804111803a004436b85ff00de217c0b0822681d32a3462d849b07ce313c1d383608187376405e8df9003a34f46f487c3195d02f66fc8c431bb232bc0bc801d002234f416a85710702158c18c83770d9a1c9c28d85af017a123cae789750c8e030c3f787eb04aa1f544068999297213bc1ee40e5817a4afa056c01d16e5023614a8346811308945d1401d80220ce400e406b922a406a01dc3ab2e4100760bc801d196e004400e80ad0112331a00ec011007601ac07480ad2416007408880e509ee015c70880892bc637a201dc01100d6007407289f1141205b40b1803a811301ac074808d0f8a1f34904882f112202246fc8caf06c615a41248cf8811b0044035801d0e5202341b183510112004400e81ed0222039427b8891095220a4419811b19ae334409f85690279046eb93811a811b0444989893d18f901ae008808d00d60da400e81ed0e520d44551811b80ae2bb2046c111025201ac1b48089802200740748df30e52046c657406b802203a400e81110e520234035812902820d8c1a88caf00ae37ca035c06b011200740f683491545050600880e9015a482c0f68111147a4fd44b7408d822203a4112821703da29fa044c01d03da2bb2035c011015a00740f6811101d2057c0a0808d00d602241db83f51c222b9c6f6905b1c61050600e864e80d7004408880ad01d208947cd8141160e01ac95b8ba080d70444074806a82bf007408883b30452193c044c011011a08d4867401d802207b408880e9260224b43188179003a02b49058de915ca38ccb528290803b004400e892d0c624c040af80e90b0a482c0bc8111011238340bad6a5048902260bc8111256e02241148ccc82bf00440748585241605e44968631260204446fc8def0dfa057a00ec011125a18c498080e903f6482c0f6811102f205d437e801d1bde057e11493cb0bad007600886fd02be03a40bc81fb2416044407284f702522ba4114801d2d4a29fc1a782bf0cee20c43e79731051d05d60f6811101d237e40948af282bf03a40888adb025237620adc387031104fe36586cd1c21) (ReplayFast.packedGroup 6 0x4bc0bc41b78e1e06040eb81b68213597c084415d839205741d782951e9d07267a8919b05ba469a0dcc00d03f206049e6825502bb3d4c1e6919c821302cc00f922f0df103560c880df2f2e0a8406a40b5838e042419881b8808b05740e480b50089089e018802d003e420414286608423064424d41f9875e0a547a140b5879e02d20fac28f044e32aa0eec7ff18d9072603e814d1e690576799914b05ba453a00ac015152504be3e08003025e051eb3a81f4816700d40679257016504069408e3c81eb04ac1d782111ec102ce059810301f61be407a80cf019a00c4016801f004e1c2c0808687031606c435181dd02c207ec135898e820300c4016801f027623240e440b3820603ec37c8101019a051c059898f0bce093c04640b3828e05740fc810301f6033c06687af005602cc20182bb28b60a1457d402b805609bc7b682951ef109be1d783cd23b105760a3864e809309540244147820603ec37c80f5020203340c5813d131e09bc0a3815d011909be137826a811b05e4149808d12d507960f2823713d10a660e7817685272b0c1a382dd1e190a4600784110afa12d426e40c7818e46ea00ec01d1f81047600e811c82ff00740bf428f803a0a920a4c01d029100461818010851b0f2c0084045808a004207fc0ff002102ae0558010828700740a14287803a2d9a141c01d2add02d605a8010823f047c0084281803a4dba0bec01d02f909f65218010825f04bc00841b38366004213dc01d2d7d0886110801084f300745d3426b802200741a0417382e60042132c01d0bb5098e56a8010820b0074082425d803a2d5a12dc01d2431095e00e8b6284ab0074590424b803a4cba124c5cd0021091600e8f1484872b3c0084241803a2f1a11ec01d1e5908ee00e92e8846f0074885422f803a2792113c01d18e107f600e81fc843b00748164217a0a20042105cda70021080e00e8cfc8403007452541fb85b200420fbc01d0e7907d600e8a0683e70074bb141edaed200420f4c01d1809079600e96c483bf0074a6d41cfa88a00420e4d4250021071648180108383007499641bda99a00420dbc01d266506d637d80108363490c00841af803a22820d6c51b0021068e91d801083331bcc00841938dda00420c8c7270021063e3748010831b1b9c008418b8dae00420c4c01d1a79061e00e8d34830700745594181803a0e220b4c01d1aa1058e00e831282bf00741c74159803a306a0a9c01d1831052e00e8d54827b192c0084137803a322a09ac01d191d04c600e830c824f1bc400841198dea0042086c6f7002103be00e8bb481bb00746a540db803a324a06bc01d1ab5034e375801081971bbc00840bf8a2a004205cc01d19cd02ce05081811c2d02862b885651c79021612c817880cf004400e80b2807b00740088067014200f404286b70b0a482c37e969101722fec6a18569129e12a42c4867710a2214c415883709925c8427a83fb065a21e42fe8c1b288a5a9460c40b9ad1a028603385852416310c0868c4e812700746a1408589f2007460b4077a34e45648928f7320ca2b0c3cf4075803a4812033cc5b002201d428d8727023e019c0f780c30d6e1bf40108a8913764de203acc67003a30740bc80c300ce301c61c86fd047e01d403b863718c101de50a8c6080eb007433885b9025a443c1c496c5034e0c4453490f280cf301c1bb8020807b007469e837718010036008801d001a000403380b9007a146404280e1019e4bbc7a2809322fa491c2459185231e0b6c8859167017e05e4b0b807700ea097489f947d231a4ca4185875515323f3c58980a08127004405c8085019e4bbc7a2821f007a14641fd8093079e073c0c793f2810b003405c80cb0102103c8be8085039e179c04940cb802202e401e851927e621dc92b816d024d02fe01e81c702b2413a006c01101723e0c01e8f4513e24c6489f88950bea018c105851b25c24b8c06e80e105de459c2c0918f001a462a05cc179010a0b8c0008011017203fc05f8a09227d02fe008801d017e05e405c80ff21920984129825f019646340008f4502fe0aa40c540bf82f24324627822517be032c05f913e819700440bc80b901fe432417a825304be00047a282512e1102fe00e801101720c3433a817901fe00f428c85b900325baca3182e30002597c12540b9a19200f405f913f017205b47a240b984be02e205fc011219200f428c80851e8a02e413182e3231a0004327861905c201740e740b9802200f428c8118810b05b401ec011003a021436b85cd0dee1c2c387803d034a02745d48011003a02142e6803d0dae1bdc385870f013a43242ff9189061a3e6c06b913e813b027411a403d803a004404285cd23123d140a682dd22ea45f4bb680b9007a4fa4a0092470832037c967968f026a06b41a040b98022021492191891e8a0b748be8619000205348ba80b9231e17342fa8a99270a432417180592ae63f3c96d874915f102168c480bf019602147a240cb803a02fc187800101a64324065840f081a037c885803302963e82069c0bf081e033c97740cb834a3f3c06580fd040244fa065c0bf264648ba05fd18922fa0b747a281a523120efc16e8f4500fa45d47e79461231a45d4a31913f019a1f8c327918f031e0a4c000825115f502160a692b522e9001e0bc8011241613dc71e9281093637e470b8c6d065e)))) (q (q (ReplayFast.packedGroup 6 0xdc0bc800b048616dc09e802d01021c2c2f580e105de4fa40e7400b801603cc6f4920b18b613dc6638e3300623822006c179000200dc24d8039001603cc00681672416002c27b8db119520f9c6d280311b8a090c2db813d005a1c2c08385eb05de4f9c0e74039801603cc90584f70102126c00681671b6232a46e283e71b4a00c6b5296b9257d00b607f92bb0101000602a802d006e126c006803900020bb450489f1014e05e40238031045d01560b6800a807300e401dc1791b9208fc654403982ce0eec0bc402d801603cc01b802d0072090c2db813d01021c2c2f5821d00b900e6005816d00ae00dc0168179035e0a040fe89671b22003420785e700c900b601b920b00aa00e40bc802d0186002c27b803b0632020c95b813900f9020e7088083076e05d47074083812606ec708403b801613dc62d8083027e0234b5284cf105220c490488330fea044400584f72c4a15a401d8158811b054c3e18c4c810731a46288c65047e1b4c1d5889110ce2e3a016c1792416030c1fa808318b6300c897802c810705d46664057806e0874127405582f2002c01b805501a6015c0618c612d4a0ecc8bd83c51e964fcc86781af04be451202bc00b006e01540698057076608a41e290cf10ee4fcc14081fd022d015e905800b09ee030c041808c80ab062c01b920b001613dc08c8631007205e402a80570186023603e8e0d256e333203eccc32bc6381202bd20b02ea030a01cc179006e00e402acc5b189e008460387c318d900e6047800b006e482c27b80c32d4a04a415f8aa3161620c201bc1ad001500b606181791812333c5528174804b1d441c6400b804a002c0464025805a04c2005c037005a04c4048800b004a00e41d5817f02f100e60168286804b015c8a0400b805a002c09880912d2e0094143913c804b002c0489697230245fc0c8810d0d4e00942748571209a1694a7d80a8806f1674005c02d0016062c086813100f9002e0bc802d001604c4046400b801a00b4063800b25de55e4959947900a202cc01b400b836a193c016813100164504619828702fe0c3c075400b801a064408686a50d4e0a54095803922e22d1ca04800a8073003461d80c6805b024401c8055011a06d432786750059015601793ab28c604340d186a50192193a024d2ef00a202cc11c40398122031c00681050122031c0069697007202740c880ab0c9e06fc07c85e70bc601546c882c706ca060402440ab836a0272048c18b021a0644084825d048a00bc00680d101564fa40fc405580aa5d9c04880fb031609240868343250d03ee12693f11d610246125825d12b50156bb3827303160924086870b0e1e091c052403980aa065a017c25d01f50096048802f007206440da810d03162824125825d026207cc327827b081e06fc8b4907518d207dc0128308812300bc048810500190246048802f02560a5406380fd28c648bc99191708123062c0868191012100be01781098316043403ec1910119015e14a807d05ba003489d92291e5d00be725805702120384126803502161044017913c8217042412682ef1d6205f2084c24f00ad02360468c3b011a00e424d800d052a04ac0d29171248e2c4c6d883a71b790236046809d8936031c006408d807205e404e81b1049202ac0fc830710ee4dc201cc0390212023404ec49b001902360c5810d0e1e1c2c0d8824902f2027404696d70c3245fa04ed141034a027486582c714ce0992084c0390316043412e8245001a034407dc0fd2756069413c40d1811a2c14055403981f64644759803902c603440bc81d50a4e042412896d7186601448aa41098cc6199c38586a5021903ee07d8e110266392a07dc3f3232603ec25181f30fc605e4b6b92ef186503ee2b180fb22fe41d401782ed2b1503ee2b1830f081e08dcac5805782f2015c66b40f59c7a59d46fc40eb875645fa06ac0dd06ee331a068c03929a9031e055808d256a08648bf40ab815604ac1d78f40815745dc1e48f46811b0a541e68f4680ef003c66e405580aa3d0c0a6917080ab01f416e8f408057057401580a103d100ce9239409059500c60b381f4801706442d78715001605ac016c0fb0322043461d92ef2935002e00581910b5e0e042af8719023e00b4018824d00661be40bb805524d606e40e882a103bd00ce206803316d233d202ac02d049a1be40bb926b03720a841ad4031804e063c0058191023e0764013800b032216bc1c086f924d600c2013c191004d00c62ee818f021605541d1400b8322047c354810d1cd600c40b581770016074413d808c801706442d780310d5204340b586f9023e05dc73583810016065412e808c801705cc0188113032216bc2af86a9021a055c08f81991cd618c41c086f9005605dc0ae926b10be0a8400580d100aa31748f04055830a0b7429091c68017002c14a83af0229002e10380eb00160f34830911f1a82435a005c0ab1e4a3df4777833d0c02002a018c1910b5e157c38a86a90d5a04340ab8205023e39ac1c0817307f2103495a840f006617c407080cf01be097406a816b1a5e057c01880f500ee0f24760812100aa2d5203bd0191f7a3f6c84a819d15e50156792812108020152016c035021200b42064031818e03440a68076805b02cc00f922f0b7a00c4016818b027a047cb77870b0e1e04c47d385ed043648f410781b706b2) (q (ReplayFast.packedGroup 6 0x116019804505120ddc2fa8677006205e403c81310f4e31849d7973703ca43ba022c0330cee01140bc837718c25cdc2dc8b9104da524460787b12aca5e4a022c1790d6a16cc0228055063a0c5c2e480330cee303c5c8836504fe522c758867300af50a464840558d961bf444187d3070901161bb80330d961a6c17e869b06ee1b2c94b88fd09da2c5a019c6cb0dfa1ae418c805d0b66015c02e8033076a05e2019c0330022017418c84a700fa062400784df09ba04941ec8a0d1af205e2019c05d008a17e4300808300ce1c1c2a0807b0102129c2fa809300660f64ada88650f9e24f409280f309bd00ce25884a72a62138c3e28055241200cc831833109da21fa03dc5410e0e16cc18c86b90d961bf436e888310b61f1441a83d9127a0494263818905a2139404984f70581019e04180670cee01ec04183190d9602343e988af066a024c04284ed0f910216041805d011a22bc36583190fa6024c2d986b90dfa1b7445487c5127a0c9409280850ba61e4a042c6fd10fe03042b8869d010a0622047c2132b9d023602e80830d960c6437e86b90b66220c3e3893d024a020404984b1010b03cc201408380ba16cc18c86b90d961bf402bc3772b0a52e447e83970fda220c2768056808b011402e832300ce16cc18c86cb0cee024c1d5860510de1d1403d83328103062403ec4a9012501ee1b880ef13ba050a033c05d2bae19b411587cb10c20c8ca75405d80ce05a4033805d051217d433b97370a4e094422081230f961f143d292830fa201ec318801102f204c400a83f9047e08941348379031201cc38e822307d20e749cf829880f7019c33b867100ba5cdc13681230f8a4c0cbc980b9044e16e4144967f13d9019e1bb805d06320a2a02ec67702f208fc022805c80cb069478d405d8bea05a40779737034e09b40a180b927f255941bc40598af62774a48827f04f61ab4512405781260d4c022c377056500060228000809f013c000405582a20002023c165000100f60b58000807305c4000403782de0002016c1930001009e0c680008023049c000400981960002001c00102c20004001813d00224f9462b81270012003c26f8039234500460008003024e0024007816109c900260008009000605ac09e812707de1be430c8011006e00f4013802d1e660ebc8a6403da2320ebc78e402780020044001816b001204f41f782cd010a3d74078817904a63c240218ed3004e3d3411b803c804f0004001816b027a0fbc00480111eba009c7b2846d02ae02d4774404382c2000201ec001000605ac09e83ef0012049c18286f8806f00040088003024e05ac004813d07de1be430c8f5f223600dc0bc8259229d00de000800302d604f41f7812700121be430c802d826248b4141825d1db601ea008c003027a0042004c49b000200240b081ef120203e401640118ad637140e18dee80130004001813d020654941f7838b0316055c21f800100064eb40b58193024e18c4a97804500ce004414396a5053a46c419f91be800700040b7818b03321c3c0c88009006e06bc0fe821d0006398c13f959b21d1000e0c58199032200dc385800303f607140fe93e88007000400180370302062c0cc8191035e05ac004800b0079000e000818b0332064401b81af02c205ac004870d04aa08040ee80030016241447881290186137c9ab826a8007062c0cc8191045e0954387870b04761c34b7781ed046204b48d18002806f062c0cc8009006e04b400540378012062c0cc870f0e1608ec0f081eb006d000e0a38002807b1f040bc4037831616fc4e74009802a0022011c17d050e1b342b4801109f249ea008c18900622f5a004c18b0332064400492f51c0e120423e80e30c5100260c5800103320644098816b008600f40bc80ad008e59d40cc817902621c2c001801100460ec404f8261006e3d7c7878e3528f20022008c00103321c2c00883c918f24704a3c957914420022023c04718b500f6098804302fa00f406180472cea479c0628f72808f2fa40bc80dd064e331a021c043008e45741d68f36808f0ebc1e08f3c80873ce48ac809f22c100e602c826a805b09acb8040278c220e2c016401b835a09d200ac0f302f20054a4b801b0dfe07bc013813501de0374010854304b60132013c01503de05e401c802717d2331c62d82252c0238f2013c01502f200e407994970036009c5d18bdf0aca568c5fc4027802a05e401c80f3292e006c0138043189e1594ad18c6c808700540bc8039004e03cca4b801b0a861bfc112804d2c0207c2013c58501e60054a4b801b026232dc2b28863074e457a00ac179008e005435c8225004e0154193804280ab005435c81350306035cb1a854f0dfa49dc12d8792804f00040bc8015008e015409a96350f96206c3dc886101ba060c11280f302620ea40a0818704b6046c2aa809b07b20a7c231810f04da123c0b480270bce078a02ac179008e005411286b900aa010e5518cd7008632a202ac047006205e400a82252c6a58043e58af30f722cdc6e7404782f200045ef8ba3172203bc0798bf905aa15c40b08402807300c401c81ef17d100e607994970036095c0188ba300d2159416a8bf8806f08d4132802507663c4a018c2fb02f100b600086f9024e026200ec167030d003620780cf01be0f92005c70f0e165d9c05282e126320072000c00d0002) (ReplayFast.packedGroup 6 0xc6004801b241600a453b800d043e001437e879324ee573c010806907a9006e00692b3046a0a3401885e9007a006a018c009001a08d413e86a5256617ac08383f0805f00a40bc800d043e001406a80dd18b60b5c4ff40298012301c006821f026a00145d1803117fa31f465781790dfa4f7c6548aad00da154455187cf06ce0c9418b8270803f003410f8005003e301c09a8ccd00063344365800128e2069c63e401f8006007c014816902f2003410f95cf0f8a1f44014814b06f2069c0054029801a087c1558004803f0024002802118c20ddc0018c6700f20004390831d069a303a006c01f0019003e0bc86370b9200141fa8c6701ca052a006c009001a003c0bc8029031600bcace81b304421c2c09881992436597c01c92e316b100be014818b04fa05e40028c61199a05a475a82d4805305e4006800513da31846668e410632000405d400d801a007c4f68168803f003c1d98178801b007c2e4800506ee4fac004800f000a0ddc00f85c907ea062c13e800d01a9007e00283770051006613e818b000a1b046338079000222cc301400f82f20064005801906e2003c13e86a90316007c7c981d304ee00f40e08904803f27b4007827d031606b4098803d00122414126801f006a0fdc13a4019801e05e413e86a5031600bc11e801921a600dc9a8911304a6452412e824b03e6497c16f8fec806f5d9c9f88fec803309f40c59429003100be13e818b0262006601e853f16dd003e0078019005327b466640198012003c60381792416001437e93c70c39003e004802902f2482c00286fd0d9e27b400783770032310c6308c3907c2085200cc00502f20b542b48018801f00240bc920b000a1bf40108169001e1872014c179000a316c66380dd055608a44f68e32800f001460380210f86313a002cc6d0012335c00386ff0e061c043498705000a37e452c8d1b122a27b41ec805f01b222f40578af3024a01c2002c029000a035a014c0070e06335c0bc827d0316391c14b8e4a800b002400380e90e021c0c37f8cd702f237e47238d1b257e0a5c339827f000a1f343e38e4b0f1e1fb41208685005e1abc0d0816315e63acc0ad4007801200a4905800719ae05e472382290c12581a017c0092416228c094839703520bd400580971cc500a60048df904fa062c0038cd702f2385c7258e47095223d2003c00919ae001c0178675006e064413e81bd0d4a087c105976b017a0f64ae787cd105e385c5798553005100de0bc8003016200240178e3d2dde000c12680071bf2335c0bc8e1709f244b411f8e4a805f002466b8179005e05e45fc822503e2373c0048cd72b9e1f3c03680bc8067035c725876517f100be90581f1009a2fe2003c009035a001a013c0091bf1002e013800a805700040254027a6fa31ca00ac009195d003e0c3866b02d10026004800f006e010c26f400f806e003a004c01500121a9c0798198802b004400780150006193a00ac0270012005491b8040803b007406e4027805e000c0138585030203cc01e80430806218c045802b007e123c0498e1106aa32ec6828d5d02f100be001802703d207dc368802f000203cc0218403074e0b4a017c0270b0a03cc0374027804e08bc04a8043004e08bc0178003017e022c0a4855d09ca00f40f7801504aa193c07c82730bce04141a3402f8006009c11780bf011601dc2ae81e9001216bc782802f0086100c48980e1038200f412a864f049e05dc4e4402f800602fc09d8047042d009e0c0802f0066000c25f855d017e01dc0458049000602fc0134049a75a010c20184e5134e03dc0278051007a0122028d1a523561484847404f839a5bc2024c1db10721dc402482dd233e415cba2901080933d5477397451da100ce704802f805e00cc24d403f90c602847aa91ab05ba467a019c181017e000c2ce8077157611f4148402f830203cc0018027811600f40ae400b828604d2004c70f0e1a00b4013870b0012005411d802f0066170401f800b19b658ea017c2110e161c3c00a823b0e1a00b4004813b009e00bc0d28052807f1c2c387801504761c340168027001200cc2e0800b0c5500ce016870b2b3a5bd4131401982f20394706400d995e01fc65b40059d6219cc1b2827f00ae2772000c019000a01cc0068011006617d433b803f026a05e49a485b90ce200041f494290262080c4ee830102b900fe9fb800c803317d40068677010e193a002c6770bea0034002808727ed00160bc803d000a087c0068033003204d49a48c07044a2e8c438818118fa0dd402a4019800a087c01985f50cee006409b80b71d6201641268181174a015200cc005043e00cc11480b70bea19dc7588059049a06040ee8054800b006433b85f500660034000c005002218c409a81790c9e177c2f3973704da01d4106803f000208c4022c2fb1745001600892ef009201440bd80cd0166177c09a800504da00fa00cc00d0bea193c9a480191876011202acf4f0c023c6a022ceff0c023c2a006c055006619dc00697370ce216e44f6826d0436041c01fc21f180e08cc53e8394801b05e401f8637001900fe0198ccc801b003401986fd195e00ee50a8ca8801b00540198cb7131605e42fa86fd0cee3ac4339824d076e00341d5912301e6003c0228145074e333466381ef154600fc01d4055806604d2022c08b23b500ce02280330041))) (q (ReplayFast.packedGroup 5 0x3400f836d029e069c005818118fa039ca3882f504be1da410f825300ca07fa00fc0050c620034551401b8336001c0bc80130bea005433a801b0356335c000800b07be31f200dc0090cea066c06181290bea1b4c11f82b70356002a00ac015002e00143188179001a333200ac0171c8d004e0bc8013002a060c00d80050c62001c3b2801500262a8a00ac009000e006c11280c302520cac3e587b90f4a0014318801505f647cc59b8ca8802b0024003801b0186007c00a80da803f0894094832b0f9621b400286310d96000409a8319047e5e9419486070d2e0f3c06c401b81de2e8c00380050c6217d400680328027004c0bc800719ae005600286310bea00ca009c1790036004c02280070026022400080070036039c009801524c62e8c37e937d06ce32a49ef899d04e249dcb20401b826a004e0008017000e0c6411f971d02d2001c00d8001047e1b2c2fa8005026218c4008801f044a58d400587cb014e1e94436867104d2181c009803d079a0b74561401f800e000418c823f2e3a03ba00dc001063208fcb8e83790fa61f1cb1a80ee802b00240008007031205e400a831906ee02ea00bc009002e062400d81790c6e0034657401b802e009a00cc02d0009005e0bc8637002e335c37e803a802f001c0bc85b30c6e08a404783b5095212b4257823f045218dc36983190b660f8c260950f065256bc3e280630f461f4c434826706f25d5c19b80170eda2e3c0768775038e082423b88b6800f001c0bc400d800208fc006400f8c9e0012006c377001d001e636800717220014006813d0042301c0158c66800f0014003800c801f53dc39088b10d321832003c13d034e001a006cc61001a003c09885c9046a0084034800500220094b6590be801f31b400c800918860014b5280210dfa18c42e489bb18721544339800f00c2303a00cc009188631b437e80050c621ad42e4801903ba5a944dd8c390aa22c8a00cc00918861bf400286310032319c50a8c388033002462186fd2d4a001401683650c62079c13f85bf0a82047410f822d2499003e33b80012e62319a006c0091885001e63681dd18ce301c03c8c0f00020c7439040058036301c002802106ee003400f800718b609f400c818b001d001e003801b8012003400f8179000a006c0c480e5195d006e00d800d003e001437e8023198e09f40c5800f00763342011c00d003e05e400286fd01ca037413e8093031612a447a814a80370014006801f02f21bf400d80e5012612a427c8a9f030d006e006801f000a32dc9e3807e801b00240bc800d043e0014014801b241600bc018819f00d6096cb00930b07b25a4c12b84ef0045) (q (ReplayFast.packedGroup 3 0x1409e800119a2000c002813d0002002c71b8003000a04f4000814b0006001409e800702f2000402d82d48017000c002813d0002392a001c003001d00260048df28003005c00081690012004c005836d000206240bc85f5000a19d4008814f026a08fc105801d0936003406e400b802a05e4009800b000e00042fa81a7001208fc36981890306050c0514015802e00040b4400b826a00060058007002605e400d801500022bca005c009000e004c0bc801b002a000400280110cea17d41b6814f001608fc105849b020203d4892400dacea4492005c013002a001c0bc801b19ae000600c80050c6219d42fa86cb0002) (ReplayFast.packedGroup 0 0x380010006001409e800b029600247258cd103de072c576400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36767 : (runProg 6 (evenMask 217) (s36767,get4 s36767 0) p36767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7118 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R (R Z4579 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5317 u90 90) u91 91),Z1788,Z1788⟩,⟨Z2632,(R Z5791 u107 107),Z2632,Z2632⟩⟩,⟨⟨(R Z166 u12 12),Z3833,Z7334,(R Z166 u12 12)⟩,⟨(R u117 Z1062 117),(R (R Z4937 u90 90) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),(R (R Z5430 u91 91) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2851 u53 53),(R Z6409 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4144 u84 84) u100 100),(R Z7592 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1205 u56 56),(R Z5063 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2248,(R Z5554 u107 107),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6794,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,(R Z4347 u91 91),(R Z7751 u28 28),Z625⟩,⟨Z1579,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1579,Z1579⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5674 u100 100) u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3445,Z6884,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,Z7156,(R u65 Z23 65)⟩,⟨Z866,Z4624,Z866,Z866⟩,⟨Z1826,(R (R (R Z5352 u90 90) u100 100) u102 102),Z1826,Z1826⟩,⟨Z2658,Z5821,Z2658,Z2658⟩⟩,⟨⟨Z270,Z3875,Z7490,Z270⟩,⟨(R Z1102 u30 30),(R Z4960 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5453 u91 91) u100 100) u127 127),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2951 121),Z6614,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4195 u91 91),Z7615,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5088 u84 84) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z5588 u100 100),Z2310,Z2310⟩,⟨(R Z3233 u64 64),Z6812,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4411 u56 56) u120 120),Z7780,(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1635 80),(R Z5216 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2491,(R Z5709 u102 102),Z2491,Z2491⟩,⟨Z3506,Z6905,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7216,(R u1 Z39 1)⟩,⟨Z935,(R Z4672 u127 127),Z935,Z935⟩,⟨Z1871,(R Z5376 u90 90),Z1871,Z1871⟩,⟨Z2681,(R (R Z5854 u56 56) u120 120),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z315 7),(R Z4060 u90 90),Z7519,(R u7 Z315 7)⟩,⟨Z1125,(R Z5004 u102 102),Z1125,Z1125⟩,⟨Z2145,(R (R Z5487 u91 91) u127 127),Z2145,Z2145⟩,⟨Z3018,Z6725,Z3018,Z3018⟩⟩,⟨⟨(R Z514 u12 12),(R Z4263 u90 90),(R Z7693 u28 28),(R Z514 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5128 u84 84) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,(R Z5616 u127 127),Z2348,Z2348⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R Z4475 u100 100),Z7813,(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R Z5257 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z6982 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z7274,Z88⟩,⟨Z983,(R (R Z4906 u84 84) u91 91),Z983,Z983⟩,⟨Z1949,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1949,Z1949⟩,⟨(R (R u117 Z2767 117) u125 125),Z6030,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4096,Z7562,(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,Z5514,Z2186,Z2186⟩,⟨(R (R Z3094 u28 28) u64 64),Z6751,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4311 u90 90) u127 127),Z7728,(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1499 u125 125),(R (R Z5158 u84 84) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2393 126),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4524 u102 102),Z7833,(R u80 (R u76 Z785 76) 80)⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨Z2596,(R (R Z5765 u56 56) u120 120),Z2596,Z2596⟩,⟨Z3596,Z7027,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨Z833,(R Z4594 u107 107),Z833,Z833⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5326 u90 90) u91 91) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2640,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7357 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z4941 u90 90) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5436 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),Z6486,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4154 u84 84) u107 107),(R Z7596 u28 28),(R u1 Z389 1)⟩,⟨Z1222,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2256,(R Z5565 u127 127),Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6798,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z635,(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7759 u28 28),Z635⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5196 u90 90) u100 100),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2475 u64 64),(R Z5680 u100 100),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3451,Z6889,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,Z7165,(R u65 Z27 65)⟩,⟨Z879,(R (R Z4640 u56 56) u120 120),Z879,Z879⟩,⟨Z1830,(R (R Z5356 u90 90) u100 100),Z1830,Z1830⟩,⟨Z2662,(R (R Z5829 u56 56) u120 120),Z2662,Z2662⟩⟩,⟨⟨Z290,Z3879,Z7499,Z290⟩,⟨Z1107,Z4973,Z1107,Z1107⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4215,Z7626,Z459⟩,⟨(R Z1312 u28 28),(R (R Z5096 u84 84) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2320,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2320,Z2320⟩,⟨(R u126 Z3303 126),Z6817,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4427 u102 102),Z7788,(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1640 80),(R Z5224 u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2498 80),(R (R Z5716 u102 102) u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3517,Z6921,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R Z7248 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4699 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1911 117),(R (R Z5382 u90 90) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2691 u56 56),(R (R Z5866 u56 56) u120 120),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4074 u100 100),(R Z7526 u28 28),(R u71 Z319 71)⟩,⟨Z1129,(R Z5010 u102 102),Z1129,Z1129⟩,⟨Z2157,(R (R Z5493 u91 91) u127 127),Z2157,Z2157⟩,⟨(R u57 Z3022 57),Z6734,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4271 u90 90) u102 102),Z7703,(R u76 Z520 76)⟩,⟨Z1473,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1473,Z1473⟩,⟨(R u62 Z2358 62),Z5633,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R Z4486 u100 100),Z7819,(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5262 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2560,Z2560⟩,⟨Z3566,(R Z6993 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,Z7287,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z994 u28 28),(R Z4911 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2772,Z6058,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4111 u56 56) u120 120),Z7572,(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5044 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z5519,Z2196,Z2196⟩,⟨Z3106,Z6756,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4327 u91 91) u102 102),(R Z7737 u28 28),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),(R Z5165 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),Z2407,Z2407⟩,⟨Z3390,Z6864,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4532 u102 102),Z7845,(R u80 (R u76 Z791 76) 80)⟩,⟨Z1737,(R (R Z5295 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2605,(R (R Z5771 u56 56) u120 120),Z2605,Z2605⟩,⟨Z3613,Z7050,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7138,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4602 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R (R Z5339 u90 90) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2645,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7367,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R Z4947 u90 90),Z1083,Z1083⟩,⟨Z2041,(R Z5441 u91 91),Z2041,Z2041⟩,⟨(R u57 Z2942 57),Z6515,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4167 u84 84),Z7602,(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R (R Z5075 u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2266 u12 12),(R (R Z5574 u56 56) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3204 126),Z6803,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z646,(R Z4374 u100 100),(R Z7763 u28 28),Z646⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5691 u100 100),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,Z7175,(R u65 Z31 65)⟩,⟨Z909,Z4652,Z909,Z909⟩,⟨Z1834,(R (R Z5363 u90 90) u102 102),Z1834,Z1834⟩,⟨Z2666,Z5838,Z2666,Z2666⟩⟩,⟨⟨(R Z297 u102 102),Z3883,Z7508,(R Z297 u102 102)⟩,⟨Z1113,Z4981,Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R (R Z5472 u91 91) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6713,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),Z4227,Z7631,(R u76 Z470 76)⟩,⟨Z1358,(R Z5102 u84 84),Z1358,Z1358⟩,⟨Z2332,(R (R Z5599 u102 102) u107 107),Z2332,Z2332⟩,⟨Z3318,Z6830,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4442,Z7799,Z683⟩,⟨(R u80 Z1644 80),(R Z5236 u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2507,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2507,Z2507⟩,⟨Z3524,Z6954,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7253 u28 28),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R Z4708 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1928,Z1928⟩,⟨(R (R Z2716 u84 84) u100 100),Z5978,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4080 u102 102),Z7536,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z6739,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4279 u90 90) u107 107),Z7713,(R u76 Z575 76)⟩,⟨Z1484,(R (R Z5142 u84 84) u102 102),Z1484,Z1484⟩,⟨(R u62 Z2365 62),(R (R Z5640 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z6851,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4504 u56 56) u100 100) u120 120),Z7823,(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1698 65),Z5270,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2572,(R (R Z5752 u102 102) u127 127),Z2572,Z2572⟩,⟨Z3572,(R Z6997 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3795,Z7320,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z5420 u91 91) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6358,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4124 u84 84),Z7581,(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z5535 u102 102),Z2209,Z2209⟩,⟨Z3117,Z6761,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4334 u91 91) u107 107),(R Z7741 u28 28),(R u76 Z592 76)⟩,⟨Z1553,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨Z2413,(R Z5665 u100 100),Z2413,Z2413⟩,⟨Z3422,Z6869,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z798 80),(R Z4554 u107 107),Z7852,(R u80 Z798 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5302 u127 127),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2611,(R Z5778 u127 127),Z2611,Z2611⟩,⟨Z3617,Z7088,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7148,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4614 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5346 u90 90),Z1822,Z1822⟩,⟨Z2649,(R (R Z5816 u107 107) u127 127),Z2649,Z2649⟩⟩,⟨⟨Z263,Z3866,Z7388,Z263⟩,⟨Z1095,(R Z4953 u91 91),Z1095,Z1095⟩,⟨(R Z2055 u56 56),(R (R Z5447 u91 91) u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),(R Z6551 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7607,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),(R (R Z5584 u56 56) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3209 126),(R Z6808 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z651,Z4392,Z7772,Z651⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5209 u91 91),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2487 80),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3500,Z6897,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z7185,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4664 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1838,Z1838⟩,⟨Z2674,(R Z5846 u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),(R Z3903 u84 84),Z7515,(R u7 Z305 7)⟩,⟨Z1119,(R Z4995 u100 100),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R (R Z5479 u91 91) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6720,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4244 u56 56) u120 120),(R Z7688 u28 28),Z484⟩,⟨(R u76 Z1439 76),(R Z5121 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u125 125),(R Z5608 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3323,Z6835,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4459 u56 56) u120 120),Z7808,(R u80 Z692 80)⟩,⟨(R u80 Z1651 80),(R (R Z5247 u100 100) u102 102),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5731 u102 102) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z6961 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7261,(R u65 Z68 65)⟩,⟨Z976,(R (R (R Z4728 u56 56) u120 120) u127 127),Z976,Z976⟩,⟨Z1937,(R Z5397 u90 90),Z1937,Z1937⟩,⟨(R u117 Z2755 117),Z6002,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4087 u107 107),Z7549,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5024 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R (R Z5508 u91 91) u127 127),Z2177,Z2177⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6744,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4292 u90 90),Z7723,(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1495 u125 125),(R Z5150 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2380 126),(R (R Z5650 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4516 u102 102),Z7827,(R u71 Z746 71)⟩,⟨Z1712,(R Z5278 u107 107),Z1712,Z1712⟩,⟨Z2584,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2584,Z2584⟩,⟨Z3589,Z7011,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,Z7326,(R Z162 u12 12)⟩,⟨(R u117 Z1053 117),(R Z4926 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),(R Z5425 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,Z6389,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4131 u84 84) u91 91),(R Z7588 u28 28),(R u71 Z364 71)⟩,⟨Z1187,(R Z5059 u84 84),Z1187,Z1187⟩,⟨Z2243,(R (R Z5548 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3121,Z6772,Z3121,Z3121⟩⟩,⟨⟨Z609,(R Z4340 u91 91),(R Z7745 u28 28),Z609⟩,⟨Z1564,(R Z5181 u84 84),Z1564,Z1564⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5670 u100 100),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3428,Z6878,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4564,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2620,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2620,Z2620⟩,⟨Z3632,(R Z7097 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7126,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4587 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1790,Z1790⟩,⟨Z2635,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2635,Z2635⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3835,Z7337,(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1064 117),(R Z4938 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),(R (R Z5431 u91 91) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2863 117),(R Z6410 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4146 u84 84) u102 102),(R Z7593 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1206 u56 56),(R (R Z5064 u84 84) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2250,Z2250⟩,⟨(R u62 Z3181 62),Z6795,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z628,(R Z4348 u91 91),(R Z7752 u28 28),Z628⟩,⟨Z1581,(R (R Z5192 u84 84) u127 127),Z1581,Z1581⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3446,Z6885,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3692,Z7158,(R u65 Z24 65)⟩,⟨Z873,Z4627,Z873,Z873⟩,⟨Z1827,(R (R Z5353 u90 90) u100 100),Z1827,Z1827⟩,⟨Z2659,(R Z5822 u127 127),Z2659,Z2659⟩⟩,⟨⟨Z272,Z3876,(R Z7491 u28 28),Z272⟩,⟨Z1103,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1103,Z1103⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5454 u91 91) u102 102),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2953 121),Z6622,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R Z4208 u100 100),Z7616,Z436⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5089 u84 84) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2316,(R (R Z5589 u100 100) u107 107),Z2316,Z2316⟩,⟨(R Z3234 u64 64),Z6813,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4412 u56 56) u120 120),Z7781,(R (R Z675 u16 16) u30 30)⟩,⟨Z1637,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1637,Z1637⟩,⟨(R u80 Z2493 80),(R Z5710 u102 102),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3509,(R Z6907 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z7217 u28 28),(R u1 Z40 1)⟩,⟨Z938,Z4676,Z938,Z938⟩,⟨Z1893,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1893,Z1893⟩,⟨Z2682,(R Z5856 u127 127),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z316 7),(R Z4063 u91 91),Z7520,(R u7 Z316 7)⟩,⟨Z1126,(R Z5005 u102 102),Z1126,Z1126⟩,⟨Z2149,(R Z5488 u91 91),Z2149,Z2149⟩,⟨(R u57 Z3019 57),Z6726,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4266 u90 90) u100 100),(R Z7694 u28 28),(R Z515 u12 12)⟩,⟨(R Z1470 u30 30),(R (R Z5132 u84 84) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R Z4476 u100 100),Z7814,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5258 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z5738 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6983,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,Z7276,(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z4907 u84 84),Z986,Z986⟩,⟨Z1950,(R Z5406 u90 90),Z1950,Z1950⟩,⟨(R (R u117 Z2769 117) u125 125),Z6031,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4099,Z7564,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,Z5515,Z2187,Z2187⟩,⟨(R (R Z3097 u28 28) u64 64),Z6753,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4315 u91 91),(R Z7733 u28 28),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u126 Z1530 126),(R (R Z5159 u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R (R Z5655 u100 100) u102 102),Z2401,Z2401⟩,⟨Z3385,Z6861,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z787 80),(R Z4527 u102 102),Z7834,(R u80 Z787 80)⟩,⟨Z1732,(R (R Z5289 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2598,Z5766,Z2598,Z2598⟩,⟨Z3609,Z7028,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7133 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4595 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),(R Z5327 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,(R Z5800 u107 107),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7359 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z4942 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5437 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6502,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4159 u84 84),Z7598,(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R Z5071 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,Z5566,Z2259,Z2259⟩,⟨(R u126 Z3201 126),Z6799,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z638,(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7760 u28 28),Z638⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5197 u90 90) u102 102),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z5684 u56 56) u100 100) u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3452,Z6890,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z7167,(R u65 Z28 65)⟩,⟨Z882,(R Z4647 u127 127),Z882,Z882⟩,⟨Z1831,(R (R Z5357 u90 90) u100 100),Z1831,Z1831⟩,⟨Z2663,(R Z5831 u127 127),Z2663,Z2663⟩⟩,⟨⟨Z294,Z3880,Z7503,Z294⟩,⟨Z1108,(R (R Z4976 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6675,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4216,Z7627,(R Z461 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5097 u84 84) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2321,(R Z5596 u100 100),Z2321,Z2321⟩,⟨(R u126 Z3306 126),Z6818,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4431,Z7791,(R u80 Z679 80)⟩,⟨Z1641,Z5228,Z1641,Z1641⟩,⟨(R u80 Z2499 80),(R (R Z5718 u102 102) u107 107),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3519,(R Z6922 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7249 u28 28),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z4700 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),(R (R Z5383 u90 90) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),(R Z4075 u100 100),(R Z7527 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5011 u102 102) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R Z5494 u91 91),Z2159,Z2159⟩,⟨(R u57 Z3029 57),Z6735,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4272 u90 90) u102 102),Z7705,(R (R Z545 u91 91) u107 107)⟩,⟨Z1475,(R (R Z5138 u84 84) u102 102),Z1475,Z1475⟩,⟨(R u62 Z2360 62),(R (R Z5635 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R Z6846 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R Z4487 u100 100),Z7820,(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2561,(R (R Z5746 u102 102) u127 127),Z2561,Z2561⟩,⟨Z3568,(R Z6994 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,Z7308,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z996 u28 28),(R Z4913 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1986 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),Z6079,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4112 u56 56) u120 120),Z7575,(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5046 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z5527 u100 100),Z2198,Z2198⟩,⟨Z3114,Z6757,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4330 u91 91),(R Z7738 u28 28),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2408,(R (R (R Z5662 u100 100) u102 102) u127 127),Z2408,Z2408⟩,⟨Z3412,Z6865,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4536 u102 102),Z7846,(R u80 (R u76 Z795 76) 80)⟩,⟨Z1746,(R Z5297 u127 127),Z1746,Z1746⟩,⟨Z2607,Z5772,Z2607,Z2607⟩,⟨Z3614,Z7082,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,Z7142,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4604 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R Z5341 u90 90) u102 102),Z1819,Z1819⟩,⟨Z2646,(R (R Z5810 u107 107) u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,Z7372,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1086,Z1086⟩,⟨Z2052,(R (R Z5442 u91 91) u127 127),Z2052,Z2052⟩,⟨(R u57 Z2943 57),Z6526,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4168 u84 84),Z7603,(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2267 u12 12),(R Z5576 u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3206 126),Z6804,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z647,(R Z4379 u102 102),(R Z7764 u28 28),Z647⟩,⟨Z1606,(R Z5206 u90 90),Z1606,Z1606⟩,⟨Z2482,(R (R Z5692 u100 100) u127 127),Z2482,Z2482⟩,⟨Z3477,Z6894,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7176,(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4654,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R (R Z5366 u90 90) u102 102),Z1835,Z1835⟩,⟨Z2668,(R (R Z5840 u56 56) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R Z298 u102 102),Z3884,(R Z7512 u28 28),(R Z298 u102 102)⟩,⟨Z1114,(R (R Z4988 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R Z5474 u91 91) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6717,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,Z4232,Z7634,Z473⟩,⟨(R Z1363 u28 28),(R Z5108 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z5601 u102 102),Z2336,Z2336⟩,⟨Z3319,Z6831,Z3319,Z3319⟩⟩,⟨⟨Z686,Z4443,Z7800,Z686⟩,⟨(R u80 Z1646 80),Z5241,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2509 57),(R Z5725 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,Z6955,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7254 u28 28),(R u65 Z65 65)⟩,⟨Z971,(R (R Z4723 u56 56) u120 120),Z971,Z971⟩,⟨Z1930,(R Z5390 u90 90),Z1930,Z1930⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z5986,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4083,Z7537,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2167,(R (R Z5502 u91 91) u127 127),Z2167,Z2167⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4283 u90 90),Z7714,(R u76 Z576 76)⟩,⟨Z1485,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2367 62),(R Z5642 u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z6852,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4506 u100 100),Z7824,(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1700 65),Z5271,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,(R Z5753 u107 107),Z2579,Z2579⟩,⟨Z3574,(R Z6998 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7322 u28 28),Z141⟩,⟨(R Z1047 u53 53),(R (R Z4920 u84 84) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1993 7),(R Z5421 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6359,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4127 u84 84) u90 90),Z7583,(R u71 Z361 71)⟩,⟨Z1177,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1177,Z1177⟩,⟨Z2210,(R (R (R Z5539 u56 56) u102 102) u120 120),Z2210,Z2210⟩,⟨Z3118,Z6766,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4335 u91 91) u107 107),(R Z7742 u28 28),(R u76 Z596 76)⟩,⟨Z1554,(R (R Z5177 u84 84) u127 127),Z1554,Z1554⟩,⟨Z2423,(R Z5666 u100 100),Z2423,Z2423⟩,⟨Z3424,Z6874,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z799 80),(R Z4555 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5304 u56 56) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2612,(R (R Z5780 u56 56) u120 120),Z2612,Z2612⟩,⟨Z3618,Z7090,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7153,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z4618 u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z5347 u90 90),Z1823,Z1823⟩,⟨Z2651,Z5817,Z2651,Z2651⟩⟩,⟨⟨Z267,Z3868,Z7389,Z267⟩,⟨(R Z1097 u30 30),(R (R Z4955 u91 91) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5448 u91 91) u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z2947 57),(R Z6555 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7608,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6809,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z652,Z4399,Z7777,Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5210 u91 91) u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2488,(R (R Z5701 u100 100) u127 127),Z2488,Z2488⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,Z7202,(R u1 Z36 1)⟩,⟨(R Z915 u90 90),Z4666,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1839,(R (R (R Z5372 u90 90) u102 102) u127 127),Z1839,Z1839⟩,⟨Z2675,(R (R Z5850 u56 56) u120 120),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),(R Z3915 u91 91),Z7516,(R u7 Z306 7)⟩,⟨Z1121,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6721 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4255 u90 90) u91 91),(R Z7689 u28 28),(R Z491 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2345 u125 125),Z5610,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3324,Z6836,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z693 80),Z4462,Z7809,(R u80 Z693 80)⟩,⟨(R u80 Z1652 80),(R (R Z5249 u100 100) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2541 121),(R Z5732 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,(R Z6972 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,Z7262,(R u65 Z69 65)⟩,⟨Z977,(R Z4732 u127 127),Z977,Z977⟩,⟨Z1939,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1939,Z1939⟩,⟨(R u117 Z2757 117),Z6011,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4088 u107 107),Z7557,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z5509 u100 100),Z2180,Z2180⟩,⟨Z3071,Z6745,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),(R Z4294 u90 90),Z7724,(R u76 Z580 76)⟩,⟨(R Z1496 u125 125),(R Z5151 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4519 u102 102) u107 107),Z7828,(R u71 Z748 71)⟩,⟨Z1723,(R Z5279 u107 107),Z1723,Z1723⟩,⟨Z2586,(R Z5759 u107 107),Z2586,Z2586⟩,⟨Z3591,Z7012,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3824,Z7329,(R Z163 u12 12)⟩,⟨Z1054,Z4930,Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5426 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6394,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4132 u84 84) u91 91),(R Z7589 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1193,(R Z5060 u84 84),Z1193,Z1193⟩,⟨Z2244,(R Z5550 u127 127),Z2244,Z2244⟩,⟨Z3123,Z6774,Z3123,Z3123⟩⟩,⟨⟨Z615,(R Z4342 u91 91),(R Z7746 u28 28),Z615⟩,⟨Z1566,(R (R Z5182 u84 84) u127 127),Z1566,Z1566⟩,⟨(R Z2449 u107 107),(R (R Z5671 u100 100) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,Z6879,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4567,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1765,(R (R Z5314 u90 90) u91 91),Z1765,Z1765⟩,⟨Z2623,(R Z5788 u127 127),Z2623,Z2623⟩,⟨Z3633,Z7100,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7128 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R Z4591 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R (R Z5321 u90 90) u91 91),Z1791,Z1791⟩,⟨Z2637,(R Z5796 u107 107),Z2637,Z2637⟩⟩,⟨⟨Z194,Z3837,(R Z7353 u28 28),Z194⟩,⟨(R u117 Z1067 117),(R Z4939 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),(R (R Z5432 u91 91) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2864 117),Z6418,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4148 u84 84) u102 102),(R Z7594 u28 28),(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R Z5066 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,(R (R Z5558 u107 107) u127 127),Z2253,Z2253⟩,⟨(R u62 Z3182 62),(R Z6796 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z631,(R Z4350 u91 91),(R Z7754 u28 28),Z631⟩,⟨Z1582,(R (R Z5193 u90 90) u91 91),Z1582,Z1582⟩,⟨Z2454,(R (R Z5678 u100 100) u107 107),Z2454,Z2454⟩,⟨Z3447,Z6887,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,Z7163,(R u65 Z25 65)⟩,⟨Z875,Z4632,Z875,Z875⟩,⟨Z1828,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1828,Z1828⟩,⟨Z2660,(R (R Z5825 u56 56) u120 120),Z2660,Z2660⟩⟩,⟨⟨Z285,Z3877,Z7494,Z285⟩,⟨Z1104,(R (R Z4965 u91 91) u127 127),Z1104,Z1104⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5457 u91 91) u102 102),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2955 121),Z6646,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R Z4211 u102 102),Z7623,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5090 u84 84) u91 91) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2318,(R Z5591 u100 100),Z2318,Z2318⟩,⟨(R Z3235 u64 64),Z6814,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4420 u127 127),Z7783,(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1638 80),(R (R Z5221 u91 91) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2495 80),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3512,Z6918,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z7218,(R u1 Z41 1)⟩,⟨Z940,(R (R Z4683 u56 56) u120 120),Z940,Z940⟩,⟨(R Z1894 u53 53),(R Z5380 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2686,(R (R Z5860 u56 56) u120 120),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z317 7),(R Z4064 u91 91),(R Z7522 u28 28),(R u7 Z317 7)⟩,⟨Z1127,(R Z5006 u102 102),Z1127,Z1127⟩,⟨Z2151,(R Z5489 u91 91),Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6727,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4267 u90 90) u100 100),(R Z7695 u28 28),(R Z518 u12 12)⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z5629 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,(R Z6843 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4480 u100 100) u107 107),Z7815,(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5259 u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z6988,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,Z7283,(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R (R Z4909 u84 84) u100 100),Z989,Z989⟩,⟨Z1977,(R (R Z5407 u90 90) u127 127),Z1977,Z1977⟩,⟨(R (R u117 Z2770 117) u125 125),Z6050,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z334,Z4100,(R Z7568 u28 28),Z334⟩,⟨(R u71 Z1165 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z5516,Z2188,Z2188⟩,⟨Z3102,(R Z6754 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z586 76),(R Z4316 u91 91),(R Z7734 u28 28),(R u76 Z586 76)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R (R Z5656 u100 100) u102 102),Z2402,Z2402⟩,⟨Z3386,Z6862,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z788 80),(R Z4528 u102 102),Z7843,(R u80 Z788 80)⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨Z2599,Z5768,Z2599,Z2599⟩,⟨Z3610,Z7031,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3654,(R Z7134 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4596 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5329 u90 90) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2643,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7360 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z4945 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z5438 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6506,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4162 u84 84),Z7599,(R u1 Z396 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5072 u84 84) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2264 u12 12),(R (R Z5569 u56 56) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3202 126),Z6801,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z641,Z4371,(R Z7761 u28 28),Z641⟩,⟨(R Z1603 u127 127),(R (R Z5199 u90 90) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5686 u100 100) u127 127),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3454,(R Z6891 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z7168,(R u65 Z29 65)⟩,⟨Z887,(R Z4648 u127 127),Z887,Z887⟩,⟨Z1832,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1832,Z1832⟩,⟨Z2664,(R (R Z5835 u56 56) u120 120),Z2664,Z2664⟩⟩,⟨⟨(R Z295 u102 102),Z3881,Z7506,(R Z295 u102 102)⟩,⟨Z1110,(R Z4978 u127 127),Z1110,Z1110⟩,⟨(R u57 Z2091 57),(R Z5467 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6682,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4220 u107 107),Z7628,(R Z462 u12 12)⟩,⟨Z1353,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1353,Z1353⟩,⟨Z2323,(R (R Z5597 u100 100) u127 127),Z2323,Z2323⟩,⟨(R (R Z3315 u120 120) u127 127),Z6822,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4434 u107 107),Z7796,(R u80 Z680 80)⟩,⟨(R u80 Z1642 80),(R (R Z5232 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2500 80),(R (R Z5719 u102 102) u107 107),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3521,Z6948,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R Z7250 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4704,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1919 u102 102),(R (R Z5384 u90 90) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4076 u100 100),(R Z7528 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5013,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R (R (R Z5496 u56 56) u91 91) u120 120),Z2161,Z2161⟩,⟨(R u57 Z3030 57),Z6737,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4275 u90 90),Z7707,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1476,(R (R Z5140 u84 84) u102 102),Z1476,Z1476⟩,⟨(R u62 Z2362 62),Z5636,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4488 u100 100),Z7821,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5267 u102 102) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2563,Z2563⟩,⟨Z3569,(R Z6995 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,Z7309,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z4914 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),Z6350,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4119 u127 127),(R Z7578 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,(R (R (R Z5529 u56 56) u100 100) u120 120),Z2202,Z2202⟩,⟨Z3115,Z6759,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4331 u91 91),(R Z7739 u28 28),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u126 Z1546 126),(R (R Z5171 u84 84) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2409,(R (R Z5663 u100 100) u107 107),Z2409,Z2409⟩,⟨Z3413,Z6866,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z4542 u56 56) u102 102) u120 120),Z7848,(R u80 (R u76 Z796 76) 80)⟩,⟨Z1758,(R (R Z5300 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2608,Z5774,Z2608,Z2608⟩,⟨Z3615,Z7084,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z7145,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z5342 u90 90),Z1820,Z1820⟩,⟨Z2647,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,Z7373,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4951 u90 90) u127 127),Z1088,Z1088⟩,⟨(R Z2053 u56 56),(R (R (R Z5443 u91 91) u100 100) u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2944 57),(R Z6533 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4172 u84 84),Z7604,(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2280,(R (R Z5578 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u126 Z3207 126),Z6806,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z649,Z4383,(R Z7765 u28 28),Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5207 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2485,Z2485⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R Z7178 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4662 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R (R Z5367 u90 90) u102 102),Z1836,Z1836⟩,⟨Z2669,(R Z5842 u127 127),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z302 7),Z3885,Z7513,(R u7 Z302 7)⟩,⟨Z1115,(R Z4990 u127 127),Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R (R Z5475 u91 91) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6718,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4236,Z7639,(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2339,Z2339⟩,⟨Z3321,Z6832,Z3321,Z3321⟩⟩,⟨⟨Z687,Z4450,Z7801,Z687⟩,⟨(R u80 Z1649 80),(R (R Z5244 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2516 57),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3527,Z6956,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7255 u28 28),(R u65 Z66 65)⟩,⟨Z973,(R (R Z4724 u56 56) u120 120),Z973,Z973⟩,⟨Z1931,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1931,Z1931⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z5990 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4084,Z7547,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5020 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4288 u90 90),Z7715,(R u80 (R u76 Z577 76) 80)⟩,⟨Z1487,(R (R (R Z5147 u84 84) u102 102) u127 127),Z1487,Z1487⟩,⟨(R u62 Z2368 62),(R (R Z5644 u56 56) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z6853,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4510 u100 100) u127 127),Z7825,(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,(R Z5754 u107 107),Z2581,Z2581⟩,⟨Z3575,(R Z6999 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z157,Z3818,Z7323,Z157⟩,⟨(R Z1049 u53 53),(R Z4921 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),(R Z5423 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),(R Z6363 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4128 u84 84) u90 90),Z7584,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1182,(R (R Z5057 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2212,(R (R Z5541 u102 102) u127 127),Z2212,Z2212⟩,⟨Z3119,Z6767,Z3119,Z3119⟩⟩,⟨⟨Z599,(R (R Z4336 u91 91) u107 107),(R Z7743 u28 28),Z599⟩,⟨Z1557,(R Z5178 u84 84),Z1557,Z1557⟩,⟨Z2429,(R Z5667 u100 100),Z2429,Z2429⟩,⟨Z3425,Z6875,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z800 80),(R Z4556 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1762 u100 100),(R Z5306 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,(R Z5782 u127 127),Z2613,Z2613⟩,⟨Z3619,Z7092,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7154,(R u65 Z21 65)⟩,⟨Z859,(R (R Z4619 u107 107) u127 127),Z859,Z859⟩,⟨Z1824,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1824,Z1824⟩,⟨Z2655,Z5818,Z2655,Z2655⟩⟩,⟨⟨Z268,Z3873,Z7392,Z268⟩,⟨(R Z1098 u30 30),(R Z4956 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5449 u91 91) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2948 57),(R Z6562 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u84 84),Z7613,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5586 u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3231,Z6810,Z3231,Z3231⟩⟩,⟨⟨Z657,Z4404,Z7778,Z657⟩,⟨Z1633,(R (R Z5211 u91 91) u102 102),Z1633,Z1633⟩,⟨(R u80 Z2489 80),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3503,Z6899,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,Z7203,(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4670 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1843,(R (R Z5373 u90 90) u107 107),Z1843,Z1843⟩,⟨Z2676,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z309 7),(R Z3939 u107 107),Z7517,(R u7 Z309 7)⟩,⟨Z1123,(R Z5002 u102 102),Z1123,Z1123⟩,⟨(R Z2131 u107 107),(R Z5481 u91 91),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6723,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z509,(R (R Z4256 u90 90) u91 91),(R Z7690 u28 28),Z509⟩,⟨Z1447,(R (R Z5126 u84 84) u127 127),Z1447,Z1447⟩,⟨(R Z2346 u125 125),(R (R Z5614 u56 56) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,Z6837,Z3326,Z3326⟩⟩,⟨⟨Z703,(R (R Z4472 u100 100) u102 102),Z7810,Z703⟩,⟨Z1654,(R Z5250 u100 100),Z1654,Z1654⟩,⟨(R u121 Z2542 121),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z6973,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,Z7268,(R u65 Z70 65)⟩,⟨Z980,(R Z4904 u84 84),Z980,Z980⟩,⟨Z1940,(R (R Z5402 u90 90) u127 127),Z1940,Z1940⟩,⟨(R u117 Z2761 117),Z6022,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4092,Z7558,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z5028 u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R Z5510 u102 102),Z2183,Z2183⟩,⟨(R Z3092 u64 64),Z6746,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7725,(R u76 Z581 76)⟩,⟨(R Z1497 u125 125),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2386 126),(R Z5652 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z6858,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4520 u102 102) u107 107),Z7830,(R u71 Z749 71)⟩,⟨Z1724,(R Z5280 u107 107),Z1724,Z1724⟩,⟨Z2589,(R (R Z5760 u107 107) u127 127),Z2589,Z2589⟩,⟨Z3593,Z7017,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3825,Z7332,Z164⟩,⟨(R u117 Z1056 117),Z4931,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2010 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6402,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4136 u84 84),(R Z7590 u28 28),(R u71 Z366 71)⟩,⟨Z1199,(R (R Z5061 u84 84) u100 100),Z1199,Z1199⟩,⟨Z2245,(R Z5552 u107 107),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6775,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z620,(R Z4343 u91 91),(R Z7749 u28 28),Z620⟩,⟨Z1572,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1572,Z1572⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5672 u100 100) u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3441,Z6880,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z808 80),Z4568,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1773,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1773,Z1773⟩,⟨Z2625,(R Z5789 u107 107),Z2625,Z2625⟩,⟨Z3635,Z7102,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7130 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4592 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1803,Z1803⟩,⟨Z2638,(R Z5797 u107 107),Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z7355 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z4940 u90 90) u100 100),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z5433 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6430,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4151 u84 84),(R Z7595 u28 28),Z387⟩,⟨Z1210,(R Z5067 u84 84),Z1210,Z1210⟩,⟨Z2254,(R (R Z5563 u56 56) u120 120),Z2254,Z2254⟩,⟨(R u62 Z3191 62),Z6797,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,(R Z4352 u91 91),(R Z7757 u28 28),Z632⟩,⟨(R Z1600 u91 91),(R Z5195 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2459,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2459,Z2459⟩,⟨Z3449,Z6888,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,Z7164,(R u65 Z26 65)⟩,⟨Z877,(R (R Z4639 u56 56) u120 120),Z877,Z877⟩,⟨Z1829,(R (R Z5355 u90 90) u100 100),Z1829,Z1829⟩,⟨Z2661,(R Z5827 u127 127),Z2661,Z2661⟩⟩,⟨⟨Z287,Z3878,Z7497,Z287⟩,⟨Z1105,Z4966,Z1105,Z1105⟩,⟨Z2083,(R (R Z5458 u91 91) u102 102),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6666,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z457,(R Z4212 u102 102),Z7625,Z457⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2319,(R Z5592 u100 100),Z2319,Z2319⟩,⟨(R u126 Z3302 126),Z6816,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4422 u100 100),Z7787,(R Z677 u30 30)⟩,⟨Z1639,Z5222,Z1639,Z1639⟩,⟨Z2497,(R Z5715 u102 102),Z2497,Z2497⟩,⟨Z3515,Z6919,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7241,(R u1 Z42 1)⟩,⟨Z943,(R (R Z4684 u56 56) u120 120),Z943,Z943⟩,⟨(R Z1897 u53 53),(R (R Z5381 u90 90) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2689 u56 56),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4071,(R Z7524 u28 28),(R u71 Z318 71)⟩,⟨Z1128,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1128,Z1128⟩,⟨Z2154,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2154,Z2154⟩,⟨(R u57 Z3021 57),Z6731,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R (R Z4268 u90 90) u100 100),Z7702,Z519⟩,⟨(R Z1472 u30 30),(R (R Z5136 u84 84) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),(R Z5631 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6844 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4483 u100 100),Z7818,(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5261 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5742 u102 102) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,(R Z6992 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,Z7284,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z4910 u84 84) u102 102),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6055,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4102,Z7569,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R (R Z5518 u56 56) u120 120),Z2194,Z2194⟩,⟨Z3104,Z6755,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4322 u91 91) u100 100),(R Z7736 u28 28),(R u76 Z587 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2404,(R (R Z5657 u100 100) u102 102),Z2404,Z2404⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4531 u102 102),Z7844,(R u80 (R u76 Z790 76) 80)⟩,⟨Z1735,Z5293,Z1735,Z1735⟩,⟨Z2602,Z5769,Z2602,Z2602⟩,⟨Z3611,Z7045,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7135 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4600 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2644,(R (R Z5806 u107 107) u127 127),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,Z7366,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4946 u90 90),Z1082,Z1082⟩,⟨Z2030,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6514,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4163 u84 84),Z7600,(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2265 u12 12),(R Z5571 u127 127),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3203 126),Z6802,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z644,Z4372,(R Z7762 u28 28),Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5201 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R (R Z5690 u56 56) u100 100) u120 120),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,Z7170,(R u65 Z30 65)⟩,⟨Z897,Z4651,Z897,Z897⟩,⟨Z1833,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1833,Z1833⟩,⟨Z2665,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R Z296 u102 102),Z3882,Z7507,(R Z296 u102 102)⟩,⟨Z1112,(R Z4980 u102 102),Z1112,Z1112⟩,⟨(R u57 Z2093 57),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z6694,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4223,Z7630,(R Z464 u12 12)⟩,⟨Z1355,(R (R (R Z5101 u84 84) u91 91) u127 127),Z1355,Z1355⟩,⟨Z2330,(R Z5598 u102 102),Z2330,Z2330⟩,⟨Z3317,(R Z6829 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z681 80),Z4440,Z7798,(R u80 Z681 80)⟩,⟨Z1643,(R Z5234 u127 127),Z1643,Z1643⟩,⟨Z2501,(R (R Z5720 u102 102) u107 107),Z2501,Z2501⟩,⟨Z3522,Z6950,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7252 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4706 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1925,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1925,Z1925⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z5974,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4079 u102 102),(R Z7529 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R (R Z5498 u91 91) u127 127),Z2162,Z2162⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4278 u90 90) u107 107),Z7708,(R u76 Z574 76)⟩,⟨Z1481,(R (R Z5141 u84 84) u102 102),Z1481,Z1481⟩,⟨(R u62 Z2364 62),(R Z5637 u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z6849,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4502 u56 56) u100 100) u120 120),Z7822,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),(R Z5268 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2564,(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),Z2564,Z2564⟩,⟨Z3570,(R Z6996 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,Z7317,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4915 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5419 u91 91) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),Z6357,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4120 u127 127),Z7579,(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5050 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R Z5531 u100 100) u127 127),Z2207,Z2207⟩,⟨Z3116,Z6760,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4332 u91 91),(R Z7740 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1547 u90 90),(R Z5172 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2411,(R Z5664 u100 100),Z2411,Z2411⟩,⟨Z3415,Z6867,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z4543 u56 56) u102 102) u120 120),Z7849,(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5301,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2610,(R (R Z5776 u56 56) u120 120),Z2610,Z2610⟩,⟨Z3616,(R Z7085 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7147,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R (R Z5343 u90 90) u107 107),Z1821,Z1821⟩,⟨Z2648,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3864,Z7378,Z247⟩,⟨Z1089,(R Z4952 u91 91),Z1089,Z1089⟩,⟨(R Z2054 u56 56),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),(R Z6542 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7605,(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1235,Z1235⟩,⟨(R u76 Z2281 76),(R Z5580 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3208 126),Z6807,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z650,(R Z4387 u107 107),(R Z7766 u28 28),Z650⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5208 u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2486,(R (R Z5697 u100 100) u127 127),Z2486,Z2486⟩,⟨Z3498,Z6896,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7179,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z4663 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R (R Z5368 u90 90) u102 102),Z1837,Z1837⟩,⟨Z2670,(R (R Z5844 u56 56) u120 120),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z304 7),Z3886,Z7514,(R u7 Z304 7)⟩,⟨Z1118,(R (R Z4991 u100 100) u102 102),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6719,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4243 u56 56) u120 120),(R Z7643 u28 28),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),(R (R Z5114 u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z5607 u102 102) u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3322,Z6834,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z689 80),Z4452,Z7803,(R u80 Z689 80)⟩,⟨Z1650,(R Z5246 u127 127),Z1650,Z1650⟩,⟨(R u121 Z2535 121),(R Z5730 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6959,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7258,(R u65 Z67 65)⟩,⟨Z974,(R (R (R Z4727 u56 56) u120 120) u127 127),Z974,Z974⟩,⟨Z1936,(R (R Z5396 u90 90) u127 127),Z1936,Z1936⟩,⟨(R u117 Z2748 117),Z5998,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4086 u107 107),Z7548,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5023 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z6743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4291 u90 90),Z7716,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1490,(R (R Z5148 u84 84) u107 107),Z1490,Z1490⟩,⟨(R u126 Z2377 126),(R Z5646 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6854,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R Z4515 u102 102),Z7826,(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5274 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z5756 u107 107),Z2582,Z2582⟩,⟨Z3579,Z7006,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z160,Z3821,Z7325,Z160⟩,⟨Z1051,(R Z4925 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z5424 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z6379,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4130 u84 84) u91 91),Z7586,(R u71 Z363 71)⟩,⟨Z1183,(R (R Z5058 u84 84) u91 91),Z1183,Z1183⟩,⟨Z2242,Z5544,Z2242,Z2242⟩,⟨Z3120,Z6771,Z3120,Z3120⟩⟩,⟨⟨Z602,(R Z4339 u91 91),(R Z7744 u28 28),Z602⟩,⟨Z1560,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1560,Z1560⟩,⟨Z2431,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2431,Z2431⟩,⟨Z3427,Z6876,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4559,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1763 u102 102),(R (R Z5310 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2619,(R (R Z5786 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3620,Z7096,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z7155,(R u65 Z22 65)⟩,⟨Z864,(R (R Z4620 u107 107) u127 127),Z864,Z864⟩,⟨Z1825,(R (R Z5351 u90 90) u127 127),Z1825,Z1825⟩,⟨Z2656,(R (R Z5820 u56 56) u120 120),Z2656,Z2656⟩⟩,⟨⟨Z269,Z3874,Z7489,Z269⟩,⟨(R Z1101 u30 30),(R Z4959 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2949 121),Z6602,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4191 u90 90),Z7614,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R (R Z5587 u100 100) u102 102),Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z6811,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z659,(R (R Z4409 u56 56) u120 120),Z7779,Z659⟩,⟨Z1634,(R Z5215 u91 91),Z1634,Z1634⟩,⟨(R u80 Z2490 80),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7204,(R u1 Z38 1)⟩,⟨Z926,(R Z4671 u127 127),Z926,Z926⟩,⟨Z1844,(R Z5375 u90 90),Z1844,Z1844⟩,⟨Z2680,(R Z5852 u127 127),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R Z4052 u84 84),Z7518,(R u7 Z314 7)⟩,⟨Z1124,(R (R Z5003 u102 102) u107 107),Z1124,Z1124⟩,⟨Z2136,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6724,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z512,(R Z4259 u90 90),(R Z7692 u28 28),Z512⟩,⟨Z1461,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z5615,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,(R Z6839 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z4474 u100 100),Z7812,Z705⟩,⟨Z1659,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5736 u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3545,Z6978,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7273,(R u65 Z71 65)⟩,⟨Z982,(R (R Z4905 u84 84) u90 90),Z982,Z982⟩,⟨Z1945,(R Z5403 u90 90),Z1945,Z1945⟩,⟨(R (R u117 Z2766 117) u125 125),Z6029,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4095,Z7561,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5029,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,Z5511,Z2185,Z2185⟩,⟨(R (R Z3093 u28 28) u64 64),Z6750,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7727,(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1498 u125 125),(R (R Z5156 u84 84) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2390 126),(R (R Z5653 u100 100) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4523 u102 102),Z7831,(R u71 Z751 71)⟩,⟨Z1726,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1726,Z1726⟩,⟨Z2590,Z5761,Z2590,Z2590⟩,⟨Z3595,Z7018,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3830,(R Z7333 u28 28),(R Z165 u12 12)⟩,⟨(R u117 Z1058 117),(R (R Z4934 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),(R Z5429 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u56 56),Z6406,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4140 u84 84),(R Z7591 u28 28),(R u71 Z367 71)⟩,⟨Z1203,(R (R Z5062 u84 84) u102 102),Z1203,Z1203⟩,⟨Z2247,(R Z5553 u107 107),Z2247,Z2247⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6793,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z621,(R Z4344 u91 91),(R Z7750 u28 28),Z621⟩,⟨Z1574,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1574,Z1574⟩,⟨(R Z2451 u127 127),(R (R Z5673 u100 100) u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3443,Z6881,Z3443,Z3443⟩⟩,⟨⟨Z811,Z4570,Z811,Z811⟩,⟨Z1787,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1787,Z1787⟩,⟨Z2629,(R Z5790 u107 107),Z2629,Z2629⟩,⟨Z3641,Z7105,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36767 ok36767)
