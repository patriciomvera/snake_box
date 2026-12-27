import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 55528357404707) (lf 11543707692) (lf 55528357404707) (lf 55528357404707)) (node (lf 15906513093) (lf 720657313366802452) (lf 15906513093) (lf 15906513093)) (lf 131407546245323)) (node (node (lf 1155085) (lf 1053936880133685292) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 15301640278) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 972874285662797872) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 132507057856721)) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 981890277923536960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034719) (lf 1044936278686892054) (lf 53332690034719) (lf 53332690034719)) (lf 3227907)) (node (node (lf 87971467575444) (lf 131951865233436) (lf 87971467575444) (lf 87971467575444)) (node (lf 6644359235) (lf 134701181370404) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 8560226107782356140102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821))) (node (node (node (lf 1204359) (lf 9059893259) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 9371927868729675431980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 792716006916489238) (lf 6375989319) (lf 6375989319)) (lf 1974509)) (node (node (lf 253963) (lf 15033524320) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 936856483760046148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007251)) (node (node (lf 116558702747794) (lf 105557411561496) (lf 116558702747794) (lf 116558702747794)) (node (lf 12752076954) (lf 123153356161096) (lf 12752076954) (lf 12752076954)) (node (lf 9371954918371161129118) (lf 8560054952304818077732) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211535)) (node (node (lf 14966595743) (lf 15033172008) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 1103472078591655956) (lf 14295802051) (lf 14295802051)) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 4630814725) (lf 128651921014808) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 12885491776) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192783) (lf 972865489569775648) (lf 62128917192783) (lf 62128917192783)) (lf 132507192090831)) (node (node (lf 1695903) (lf 17046683659) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 139654083887216) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332377) (lf 1044949471886901328) (lf 53332287332377) (lf 53332287332377)) (lf 8523800679)) (node (node (lf 100066162565254) (lf 17046683672) (lf 100066162565254) (lf 100066162565254)) (node (lf 17114341567) (lf 8855464092651374805076) (lf 17114341567) (lf 17114341567)) (node (lf 123709958062288) (lf 7969885243834116915238) (lf 123709958062288) (lf 123709958062288)) (lf 3293467)) (node (node (lf 87046201075363972919820304) (lf 125351037042728) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1103512761596231716) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454243913) (lf 3342687))) (node (node (node (lf 1237127) (lf 116557292929064) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 15435874376) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 936839991085629478) (lf 5839167571) (lf 5839167571)) (lf 8855513644349823500462)) (node (node (lf 14026940553) (lf 123154362794056) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 8412697182392592056374) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275530) (lf 7969687075554907602964) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 69826975096895)) (node (node (lf 14698143899) (lf 128650914381848) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 1035947769116541018) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1044949475108126800) (lf 15504007331) (lf 15504007331)) (lf 3211569)) (node (node (lf 2617548835) (lf 1144039658134208552) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 1103509465343000646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 131957033582820) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 8043645201829859950636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129756332376260) (lf 101165002981396) (lf 129756332376260) (lf 129756332376260)) (lf 131407411962027)) (node (node (lf 9887652997286160605194) (lf 12885426187) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4228243495) (lf 983126) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 107764488667204) (lf 119311307415701) (lf 119311307415701)) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 123154362990688) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 116554004594760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 972878684917268506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3350935)) (node (node (lf 2214846491) (lf 864776895194464284) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 16443179144) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 8560289168072744091736) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 1335435) (lf 9060024344) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 936831194992607254) (lf 14027448519) (lf 14027448519)) (lf 1941677)) (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348821) (lf 909835985507401798) (lf 53332287348821) (lf 53332287348821)) (lf 2023603)) (node (node (lf 1237015) (lf 1144008871808172056) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 126451891093576) (lf 532509) (lf 532509)) (node (lf 53332690018385) (lf 828755801064947750) (lf 53332690018385) (lf 53332690018385)) (lf 3326223)) (node (node (lf 12819095703) (lf 16107044904) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 1103512760522489876) (lf 15369543813) (lf 15369543813)) (lf 9076870068535266394310) (lf 3490133))) (node (node (node (lf 13221568645) (lf 139647037456408) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 123158187999296) (lf 15772000427) (lf 15772000427)) (node (lf 12396716465226540187664) (lf 765702105733611556) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 132507192058031)) (node (node (lf 2214731789) (lf 981884783385329718) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 1035927976699035702) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769417) (lf 1071975467697684568) (lf 66526963769417) (lf 66526963769417)) (lf 7986798647)) (node (node (lf 48930482233367) (lf 125351037042712) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117023) (lf 1026940568519524438) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 8560199070791429079082) (lf 1859683) (lf 1859683)) (lf 3277089)) (node (node (lf 123708011454623) (lf 1026937269984591912) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852103) (lf 1103489672254357546) (lf 48933703852103) (lf 48933703852103)) (lf 57731273269289) (lf 3514795))) (node (node (node (lf 9195012228) (lf 9060679720) (lf 9195012228) (lf 9195012228)) (node (lf 97318390292621) (lf 17046683720) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1071947979906990118) (lf 6107586627) (lf 6107586627)) (lf 1974385)) (node (node (lf 1204243) (lf 1080980467862077524) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1008906380142968886) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 7010501419716539875348) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1720444884563509310)) (node (node (lf 18143888236565) (lf 1008892084880736284) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 9371972933313251541088) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603338648727339076) (lf 1044957171689521246) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309875)) (node (node (lf 6644097059) (lf 1144046255204073512) (lf 6644097059) (lf 6644097059)) (node (lf 15772278987) (lf 1103509466550960216) (lf 15772278987) (lf 15772278987)) (lf 16108036326) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 981879282807144492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129756332327052) (lf 909808497716707348) (lf 129756332327052) (lf 129756332327052)) (lf 1071986469458493610)) (node (node (lf 10537279629) (lf 14228185172) (lf 10537279629) (lf 10537279629)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070629994644) (lf 122058139828318) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 1144039658134208523) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886417590) (lf 119852807929928) (lf 12886417590) (lf 12886417590)) (node (lf 123710025195679) (lf 999900283084193824) (lf 123710025195679) (lf 123710025195679)) (lf 3383707)) (node (node (lf 2080595991) (lf 94562832187432) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 134704134160464) (lf 14161633475) (lf 14161633475)) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 1597603) (lf 100064618266648) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 119858981978166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 101165405634586) (lf 14966972619) (lf 14966972619)) (lf 62129856929839)) (node (node (lf 1695889) (lf 15704612970) (lf 1695889) (lf 1695889)) (node (lf 62125695639569) (lf 128658296356966) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287348809) (lf 1044943974328762438) (lf 53332287348809) (lf 53332287348809)) (lf 1108019663920054450)) (node (node (lf 47832447000599) (lf 14227767320) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216672815) (lf 981901273039814740) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315920) (lf 891813892429758502) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211543)) (node (node (lf 1318945) (lf 1008906378532012072) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 1103509462792863776) (lf 47834058006599) (lf 47834058006599)) (lf 9076870068535266164902) (lf 3490135))) (node (node (node (lf 11074183301) (lf 10470121500) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 131954281152576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948559) (lf 936838891574001700) (lf 16174948559) (lf 16174948559)) (lf 131407411994831)) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564863632) (lf 1144014369366540342) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15034163412) (lf 7969687071156861091852) (lf 15034163412) (lf 15034163412)) (lf 16577781943)) (node (node (lf 1269787) (lf 1008922871206674456) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 123153356161110) (lf 17114325167) (lf 17114325167)) (node (lf 6778806307) (lf 1044939579503476798) (lf 6778806307) (lf 6778806307)) (lf 3227943)) (node (node (lf 123708011454609) (lf 1008926169741606952) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874309) (lf 1103489672657010736) (lf 57729796874309) (lf 57729796874309)) (lf 66527500738633) (lf 3457381))) (node (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 125358553464916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 936842190108885034) (lf 14295916691) (lf 14295916691)) (lf 1657386792662138928)) (node (node (lf 5570207763) (lf 126452897726550) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 954868679756546112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 8191291198819703324692) (lf 122060489244874) (lf 122060489244874)) (lf 140203773386943)) (node (node (lf 1946378261) (lf 10469572636) (lf 1946378261) (lf 1946378261)) (node (lf 106115624272048) (lf 1035953266674679908) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603338648727093284) (lf 8560181070686570725444) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244351)) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 882782501905924108) (lf 129207314768067) (lf 129207314768067)) (lf 61030076604459) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9371900847131911159852) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1044916486538067988) (lf 7449747535) (lf 7449747535)) (lf 15906726117)) (node (node (lf 11610988677) (lf 704523) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 936853185225162814) (lf 47834326425623) (lf 47834326425623)) (lf 811091)) (node (node (lf 117108525670547) (lf 1144046255808168048) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819194011) (lf 1008926169741606984) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612319) (lf 7969876233336327274528) (lf 140202699612319) (lf 140202699612319)) (lf 3260685)) (node (node (lf 6375858207) (lf 589864) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 134706147426414) (lf 55531042054213) (lf 55531042054213)) (lf 108203214755541699262988326) (lf 3178833))) (node (node (node (lf 2483134469) (lf 119855827861528) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 128655075131446) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 101165808287776) (lf 16040845519) (lf 16040845519)) (lf 110621361578709332567638062)) (node (node (lf 1302663) (lf 1106040) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 131957099724906) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106505241) (lf 999910177078231114) (lf 48934106505241) (lf 48934106505241)) (lf 8523817079)) (node (node (lf 84023517546408279781031942) (lf 15435874328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070564040734) (lf 116556286312532) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025179345) (lf 999900283486847014) (lf 123710025179345) (lf 123710025179345)) (lf 3490073)) (node (node (lf 53330676293661) (lf 1026926274868150312) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263053914246) (lf 1103490771363348516) (lf 113263053914246) (lf 113263053914246)) (lf 66527500755045) (lf 3473755))) (node (node (node (lf 188423) (lf 327687) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 704584) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 792724803009511462) (lf 16174948497) (lf 16174948497)) (lf 140203773452495)) (node (node (lf 11879456909) (lf 105557948629003) (lf 11879456909) (lf 11879456909)) (node (lf 1378131176212152338) (lf 1035927976699150390) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15034163412) (lf 8560054939110678544396) (lf 15034163412) (lf 15034163412)) (lf 206716307046488)) (node (node (lf 10671595675) (lf 126450683002904) (lf 10671595675) (lf 10671595675)) (node (lf 9371810785588483047582) (lf 139646433427542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 1044943977549987910) (lf 15369789635) (lf 15369789635)) (lf 3195179)) (node (node (lf 8265006124671624773776) (lf 123153356161064) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532535098593321030) (lf 134705745166440) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 66528037642281) (lf 3457383))) (node (node (node (lf 1155211) (lf 94563771711499) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 14228062292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 882802293115224112) (lf 1744981) (lf 1744981)) (lf 132507192107185)) (node (node (lf 3422773267) (lf 9060679766) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 954868679890862144) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7010501420816051503126) (lf 1826911) (lf 1826911)) (lf 140203706269886)) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 134699570757644) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 8191327254005001420868) (lf 128108474179749) (lf 128108474179749)) (lf 3350935)) (node (node (lf 15235113123) (lf 125355869110316) (lf 15235113123) (lf 15235113123)) (node (lf 14027415693) (lf 999876092217769996) (lf 14027415693) (lf 14027415693)) (lf 1630363545428901930) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 139649520484396) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027366541) (lf 738671711876317204) (lf 14027366541) (lf 14027366541)) (lf 131407546245291)) (node (node (lf 80999653353768227677749252) (lf 12214255627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 15435874390) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 999895883427070000) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 132507057856689)) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1008911877701107776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 6125039693076896153626) (lf 69825498701911) (lf 69825498701911)) (lf 3260675)) (node (node (lf 87971467575436) (lf 10469965852) (lf 87971467575436) (lf 87971467575436)) (node (lf 13356277955) (lf 134701315588134) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041038983332) (lf 8191327255104513048646) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227973))) (node (node (node (lf 1335431) (lf 85770966892555) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 8486529189186280128556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 101165137199126) (lf 7449731143) (lf 7449731143)) (lf 16175177901)) (node (node (lf 385035) (lf 15301927012) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 15033368672) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 972885280779075652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007219)) (node (node (lf 116558232961156) (lf 123151745089560) (lf 116558232961156) (lf 116558232961156)) (node (lf 11946770586) (lf 1035953265466703944) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621381278) (lf 8560081973902582349860) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244303)) (node (node (lf 10671579287) (lf 15301640232) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 134702523645972) (lf 15369543875) (lf 15369543875)) (lf 131407143526567) (lf 3375445))) (node (node (node (lf 9463472261) (lf 131950455947288) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192777) (lf 999887087334047776) (lf 62128917192777) (lf 62128917192777)) (lf 132507192090799)) (node (node (lf 1695919) (lf 17046790270) (lf 1695919) (lf 1695919)) (node (lf 132503030833297) (lf 17046683768) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 1071971069651173456) (lf 66526426865737) (lf 66526426865737)) (lf 8523800663)) (node (node (lf 819742003734659206) (lf 116553870278680) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 9371972926716181774420) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958062240) (lf 8560081977201117233194) (lf 123709958062240) (lf 123709958062240)) (lf 3178785)) (node (node (lf 87046201075363972919787536) (lf 126450682888232) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (lf 62129454243881) (lf 3408225))) (node (node (node (lf 1368199) (lf 9060401192) (lf 1368199) (lf 1368199)) (node (lf 3288702989) (lf 15704342600) (lf 3288702989) (lf 3288702989)) (node (lf 6107603027) (lf 972868788104658982) (lf 6107603027) (lf 6107603027)) (lf 9372026984762365821102)) (node (node (lf 11879587985) (lf 128651921014856) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 981884782378696758) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275482) (lf 7674566191972782178324) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 69826438225983)) (node (node (lf 14698111123) (lf 10469310492) (lf 14698111123) (lf 14698111123)) (node (lf 4362477601) (lf 8486529217773582450784) (lf 4362477601) (lf 4362477601)) (node (lf 15772442819) (lf 999917876880851032) (lf 15772442819) (lf 15772442819)) (lf 3244337)) (node (node (lf 2885984291) (lf 1080990361923141672) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 1103500669920936016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131957033582820) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 8855301941074556616748) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362766885004) (lf 855765302188163092) (lf 114362766885004) (lf 114362766885004)) (lf 131407411765419)) (node (node (lf 95117487743109) (lf 12886040640) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 17046683734) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 108864000294982) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1085498367919587504)) (node (node (lf 14161240211) (lf 1144037459715145824) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 1008922871206674504) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424395685918) (lf 7010501426313609642016) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3482023)) (node (node (lf 2214846487) (lf 864776896133988380) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 134702926200894) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3375433))) (node (node (node (lf 1597579) (lf 94567060045848) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 12214403126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 972859992011636758) (lf 14966989007) (lf 14966989007)) (lf 1957999)) (node (node (lf 1187975) (lf 15704342535) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 131956697071716) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603593) (lf 936857583271673926) (lf 48934106603593) (lf 48934106603593)) (lf 1859795)) (node (node (lf 30238247673875) (lf 12214255640) (lf 30238247673875) (lf 30238247673875)) (node (lf 368669) (lf 128650914381896) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 828759099599880230) (lf 53332690018337) (lf 53332690018337)) (lf 3178773)) (node (node (lf 14966579351) (lf 983080) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 134702523662358) (lf 125908377182341) (lf 125908377182341)) (lf 9076870068535266394278) (lf 3359063))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 125357211287616) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 792723703497883684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140203907735759)) (node (node (lf 3288473613) (lf 1008906381149601846) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 1053942375476953142) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287234073) (lf 1044957168468295774) (lf 53332287234073) (lf 53332287234073)) (lf 7986667575)) (node (node (lf 1261056275853262868) (lf 128649974579224) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819292335) (lf 1080983764853276758) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 1044936280431722544) (lf 6913040483) (lf 6913040483)) (lf 3326241)) (node (node (lf 106113677893777) (lf 1144030862041055272) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874311) (lf 1103490771766001706) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642341) (lf 3375461))) (node (node (node (lf 9664798854) (lf 139646432772107) (lf 9664798854) (lf 9664798854)) (node (lf 130304007577771) (lf 14227783764) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107586579) (lf 792727002032767018) (lf 6107586579) (lf 6107586579)) (lf 62129856716849)) (node (node (lf 1543675923) (lf 116557293224020) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 9371972910223507357750) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 8781388850795878055956) (lf 122610245066907) (lf 122610245066907)) (lf 1720444884026638398)) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 8855473106447699329120) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603338648727339044) (lf 1071984267011932264) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408183)) (node (node (lf 3422904355) (lf 100067101294636) (lf 3422904355) (lf 3422904355)) (node (lf 14698504387) (lf 1103509466953613406) (lf 14698504387) (lf 14698504387)) (lf 16108036324) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1026915279751938092) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 936830095480979476) (lf 5436465227) (lf 5436465227)) (lf 1062978719843958954)) (node (node (lf 11611021453) (lf 14227767307) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 127555697967208) (lf 52232775721031) (lf 52232775721031)) (lf 974947)) (node (node (lf 10182728842672787832836) (lf 126452897874022) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1573049) (lf 123151745466440) (lf 1573049) (lf 1573049)) (node (lf 140202833862863) (lf 1044936279357980704) (lf 140202833862863) (lf 140202833862863)) (lf 3178765)) (node (node (lf 4228112411) (lf 94566053412904) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 134704671031384) (lf 15235375299) (lf 15235375299)) (lf 65427854647335) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 9060286488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 891797397742075930) (lf 16040714443) (lf 16040714443)) (lf 69826572574823)) (node (node (lf 1302667) (lf 16107044875) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 131956831289446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 1071965572093034566) (lf 66526963769431) (lf 66526963769431)) (lf 2007269)) (node (node (lf 47832446984211) (lf 704536) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732417495893667069982) (lf 1008922871206690900) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 909828290939273254) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227927)) (node (node (lf 53328528793625) (lf 105557948629032) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630151028807) (lf 134702523777060) (lf 56630151028807) (lf 56630151028807)) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 13221666949) (lf 94567060045864) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 12885884992) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 972867688593031204) (lf 132506252353743) (lf 132506252353743)) (lf 131407411994799)) (node (node (lf 5436219409) (lf 1080963973643681803) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 981884780365398070) (lf 1466419) (lf 1466419)) (node (lf 15034163412) (lf 7969714092754625363980) (lf 15034163412) (lf 15034163412)) (lf 1693419988264484952)) (node (node (lf 10404098780955983101962) (lf 116556286296088) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325151) (lf 1035953265466703958) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 1044942878038360132) (lf 7181492323) (lf 7181492323)) (lf 3260711)) (node (node (lf 864779649745649808) (lf 119854821228584) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745221) (lf 1103509463866605616) (lf 57730333745221) (lf 57730333745221)) (lf 66527500738601) (lf 3506533))) (node (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 126458065109076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 972870987127914538) (lf 14698569923) (lf 14698569923)) (lf 1657386792259289136)) (node (node (lf 1812127763) (lf 131950455947350) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1008911876090298432) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244826) (lf 8560262109091584475156) (lf 122060489244826) (lf 122060489244826)) (lf 140204243271902)) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 1080989262948466788) (lf 106115624272032) (lf 106115624272032)) (node (lf 128108474425541) (lf 7969930296323065118788) (lf 128108474425541) (lf 128108474425541)) (lf 3277119)) (node (node (lf 15235063971) (lf 11543429164) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 891789701160681484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 58830516477995) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 981879282807259180) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214727) (lf 1071938084302340116) (lf 5302214727) (lf 5302214727)) (lf 1941739)) (node (node (lf 11611119757) (lf 14630469639) (lf 11611119757) (lf 11611119757)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 972881982244192318) (lf 52232641372183) (lf 52232641372183)) (lf 1666396739890462770)) (node (node (lf 117108525670533) (lf 85764591550488) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013887643) (lf 1026940568519524424) (lf 12013887643) (lf 12013887643)) (node (lf 1144037465621479630) (lf 8191237162221244547104) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293453)) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 1103472078054785036) (lf 55531042021381) (lf 55531042021381)) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 4630618117) (lf 123154362794008) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667058085924) (lf 131953610063926) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1712209) (lf 882793497022201888) (lf 1712209) (lf 1712209)) (lf 110621361578709332299202606)) (node (node (lf 1433735) (lf 983051) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 15704457322) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882073) (lf 1044946173352017994) (lf 66526426882073) (lf 66526426882073)) (lf 8121147495)) (node (node (lf 819742003734659206) (lf 15704342552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 8855419056655101018196) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179297) (lf 1044936279760633894) (lf 123710025179297) (lf 123710025179297)) (lf 3162395)) (node (node (lf 53330676293657) (lf 116553870278696) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 1103500666968145956) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 57731273498697) (lf 3490139))) (node (node (node (lf 319495) (lf 327691) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 14630469704) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353681) (lf 101166210940966) (lf 132506252353681) (lf 132506252353681)) (lf 140203773452463)) (node (node (lf 14026940557) (lf 105562176667712) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 1080963973643943990) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 8560081960708442816524) (lf 1794139) (lf 1794139)) (lf 2007277)) (node (node (lf 10537361555) (lf 128649974693912) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 8412724223781565628506) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1071965575314260038) (lf 15369789603) (lf 15369789603)) (lf 3244331)) (node (node (lf 1008911880453079184) (lf 1035953265466703912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1103509464806129726) (lf 1663051) (lf 1663051)) (lf 62129453998121) (lf 3359083))) (node (node (node (lf 1269899) (lf 1026915279751708683) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 891809492369981488) (lf 48933972254741) (lf 48933972254741)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 139647037456470) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8043735284817523802176) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 828753600967917590) (lf 53332690034775) (lf 53332690034775)) (lf 1148553160883421374)) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 134700107628564) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 8560262135479863541828) (lf 130307497435301) (lf 130307497435301)) (lf 3408193)) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906463941) (lf 1044912088491556876) (lf 15906463941) (lf 15906463941)) (lf 1630361895557480490) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 55528357404677) (lf 819749695013699628) (lf 55528357404677) (lf 55528357404677)) (node (lf 15906513037) (lf 747678911131074580) (lf 15906513037) (lf 15906513037)) (lf 130307900137643)) (node (node (lf 9887580933094851559428) (lf 12885426183) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 15704342614) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 1044931879700856880) (lf 119311307530389) (lf 119311307530389)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 1053965467167572064) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8634103152771341254720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 7969714100451206758426) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 86321998758028) (lf 139648446742556) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 134701584023594) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8560262136579375169606) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 1597575) (lf 9060024331) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1026915281094344748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 882787999464062998) (lf 7449862223) (lf 7449862223)) (lf 1941733)) (node (node (lf 647179) (lf 15301640203) (lf 647179) (lf 647179)) (node (lf 35737416622125) (lf 139653010145376) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511405016791359471638) (lf 999906878543347780) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023651)) (node (node (lf 954848892909928580) (lf 11543085080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465551409306) (lf 125352379449416) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144036915530023070) (lf 972878685588357156) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260687)) (node (node (lf 12819095707) (lf 15435874344) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 1103486372243030036) (lf 15369674949) (lf 15369674949)) (lf 135805726941383) (lf 3391829))) (node (node (node (lf 10000343173) (lf 131948911722507) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 12885606464) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192721) (lf 1044923083607834656) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735783)) (node (node (lf 7600842271574581133446) (lf 100064618528822) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607889) (lf 864791188845625398) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972287513) (lf 999917873659625560) (lf 48933972287513) (lf 48933972287513)) (lf 8523800631)) (node (node (lf 18143619768341) (lf 5771952152) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117047) (lf 9371981933915436531796) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709957996704) (lf 972878685991010346) (lf 123709957996704) (lf 123709957996704)) (lf 3211553)) (node (node (lf 106113677910173) (lf 8053653544) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964805) (lf 1103503965637296166) (lf 48933166964805) (lf 48933166964805)) (lf 66527500755017) (lf 3440993))) (node (node (node (lf 1630343) (lf 125351036780555) (lf 1630343) (lf 1630343)) (node (lf 3020201997) (lf 16107044936) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 999890385868931110) (lf 6107619411) (lf 6107619411)) (lf 9372026984762097385646)) (node (node (lf 14027071633) (lf 139646433034251) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 8486511180285328752694) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 7969714097152671875092) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1720444884563640414)) (node (node (lf 8043492070650799079562) (lf 864776894657396764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 8634103170363527299168) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442787) (lf 1044953873154637912) (lf 15772442787) (lf 15772442787)) (lf 3309873)) (node (node (lf 2886000675) (lf 126451891093544) (lf 2886000675) (lf 2886000675)) (node (lf 13893198019) (lf 1103509466014089296) (lf 13893198019) (lf 13893198019)) (lf 131957033582820) (lf 3244399)))) (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 954857684640268332) (lf 94569074278532) (lf 94569074278532)) (node (lf 129756332376204) (lf 882786899952435220) (lf 129756332376204) (lf 129756332376204)) (lf 1071986469458690250)) (node (node (lf 9731940485) (lf 1105992) (lf 9731940485) (lf 9731940485)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 114361558433872) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 1053967664244621323) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1026937269984591944) (lf 12886417590) (lf 12886417590)) (node (lf 123710025195727) (lf 828753601639006240) (lf 123710025195727) (lf 123710025195727)) (lf 3514795)) (node (node (lf 4228128799) (lf 1026906483658915868) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 134703328854084) (lf 14161600707) (lf 14161600707)) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 1335443) (lf 1105944) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 116560447045686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 999881589775908886) (lf 16040730831) (lf 16040730831)) (lf 62129856929895)) (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 15301804132) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 972886380290703430) (lf 66526426882133) (lf 66526426882133)) (lf 1859763)) (node (node (lf 30238650343447) (lf 12885426200) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 1144046255204073544) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 855785095410728998) (lf 53332689952801) (lf 53332689952801)) (lf 3227925)) (node (node (lf 14966841503) (lf 17046683688) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1103503964563554326) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8781695141208057757862) (lf 3408215))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 126456722931776) (lf 15772016811) (lf 15772016811)) (node (lf 101553901350691461298454544) (lf 882795696045457444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203907735727)) (node (node (lf 5435957261) (lf 1026920777309929483) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 1080963973643829302) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 1071984263790706792) (lf 66526963769369) (lf 66526963769369)) (lf 17114783975)) (node (node (lf 1261056276323049494) (lf 8053653528) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12819292319) (lf 1026943867054456918) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 7305766433879904206896) (lf 7181475939) (lf 7181475939)) (lf 3227941)) (node (node (lf 123705863938193) (lf 126450683002920) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745223) (lf 1103500667370799146) (lf 57730333745223) (lf 57730333745223)) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 9664798852) (lf 11543085063) (lf 9664798852) (lf 9664798852)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 101166479376426) (lf 14698586323) (lf 14698586323)) (lf 62129454063665)) (node (node (lf 1812111379) (lf 123154362794070) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 9371999931821271629878) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 828753600833699860) (lf 122610245001371) (lf 122610245001371)) (lf 140204310388959)) (node (node (lf 2214830107) (lf 100066027552796) (lf 2214830107) (lf 2214830107)) (node (lf 106115288670369) (lf 1035951067651424352) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134550210374361710628) (lf 7674737355146901635140) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424567)) (node (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 666609719791747084) (lf 15772246211) (lf 15772246211)) (lf 1925227) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 954857684774584364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 972858892500008980) (lf 5436465223) (lf 5436465223)) (lf 1071985919098699946)) (node (node (lf 95118293049477) (lf 704519) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 130854232850542) (lf 52232775720983) (lf 52232775720983)) (lf 974931)) (node (node (lf 83418980732527781374738436) (lf 1080992560946429963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259563) (lf 125351037157448) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862815) (lf 8191210140623480274976) (lf 140202833862815) (lf 140202833862815)) (lf 3195149)) (node (node (lf 4228112407) (lf 12214255656) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 134705073684574) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 3293515))) (node (node (node (lf 1089541) (lf 116557292929048) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 125356540198966) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 936833394015862810) (lf 14966972615) (lf 14966972615)) (lf 69826438324327)) (node (node (lf 1433739) (lf 16107266160) (lf 1433739) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 15436021862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348761) (lf 936859782294929482) (lf 53332287348761) (lf 53332287348761)) (lf 2007253)) (node (node (lf 84022336846697872777953286) (lf 15033171992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719620923899950) (lf 1026937269984608340) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 12986944728738332016672) (lf 936849888703545382) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277079)) (node (node (lf 35736342732825) (lf 981890277923356712) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 1103486373316771876) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 3391835))) (node (node (node (lf 13221798021) (lf 94560953106443) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079633) (lf 1044925282631090212) (lf 16175079633) (lf 16175079633)) (lf 140203773485263)) (node (node (lf 9731940489) (lf 100064618807350) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 1008906378532274230) (lf 3691405347) (lf 3691405347)) (node (lf 1777876) (lf 8560027917512914272268) (lf 1777876) (lf 1777876)) (lf 206716307161192)) (node (node (lf 85232590831888008332066826) (lf 123151745466392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 1144039658134208598) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 972886383511928902) (lf 15504023779) (lf 15504023779)) (lf 3309863)) (node (node (lf 1008894837821505680) (lf 1026943867054456872) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333810761) (lf 134702926594110) (lf 57730333810761) (lf 57730333810761)) (lf 57731139051561) (lf 3359079))) (node (node (node (lf 352267) (lf 94562832187403) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 128657088397396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 999892584892186666) (lf 14698569875) (lf 14698569875)) (lf 132507192107241)) (node (node (lf 3422740499) (lf 131948912230411) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 1026926274868215872) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489179290) (lf 6125012669280108625942) (lf 122060489179290) (lf 122060489179290)) (lf 140204243271870)) (node (node (lf 2214830101) (lf 10469687324) (lf 2214830101) (lf 2214830101)) (node (lf 106115624206496) (lf 1080990362460094566) (lf 106115624206496) (lf 106115624206496)) (node (lf 130307766132933) (lf 8191291225207982391364) (lf 130307766132933) (lf 130307766132933)) (lf 3309887)) (node (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 14027415749) (lf 936825697434468364) (lf 14027415749) (lf 14027415749)) (lf 1630363545429098570) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 8412697176895033917484) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 738672811387944982) (lf 6375989323) (lf 6375989323)) (lf 15906726061)) (node (node (lf 6346382602072256233604) (lf 14630469643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907479) (lf 891820487486259268) (lf 65427317907479) (lf 65427317907479)) (lf 2023669)) (node (node (lf 85771907383428) (lf 10469212184) (lf 85771907383428) (lf 85771907383428)) (node (lf 12752142506) (lf 1144034160575987784) (lf 12752142506) (lf 12752142506)) (node (lf 1008928926708908190) (lf 8560172043696106668064) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326221)) (node (node (lf 10805829783) (lf 704552) (lf 10805829783) (lf 10805829783)) (node (lf 11953868501719538221060) (lf 1103489670241091596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407277777063) (lf 3244369))) (node (node (node (lf 2483200005) (lf 125353386082328) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 12214796342) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 891800696276959264) (lf 53331750412361) (lf 53331750412361)) (lf 132507192090855)) (node (node (lf 1695879) (lf 1138808) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 139653681234026) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332425) (lf 972891877848842320) (lf 53332287332425) (lf 53332287332425)) (lf 8121147479)) (node (node (lf 86871553228934) (lf 16107044888) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575599) (lf 1008922872817385556) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 1071957877524906022) (lf 123710025113761) (lf 123710025113761)) (lf 3195163)) (node (node (lf 87045020344130017658339344) (lf 5771952168) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126457193447558) (lf 1103503965503078436) (lf 126457193447558) (lf 126457193447558)) (lf 57731273498665) (lf 3244383))) (node (node (node (lf 581639) (lf 1138728) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 15033172040) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 882796795557085222) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 9372026984762366017742)) (node (node (lf 10805715081) (lf 1026926274868150279) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 100063611895862) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 972878683977744396) (lf 52232909905995) (lf 52232909905995)) (lf 1999084)) (node (node (lf 120407060603027) (lf 8053768216) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592305) (lf 8486511200076538052698) (lf 4362592305) (lf 4362592305)) (node (lf 15772475619) (lf 1044946176573243466) (lf 15772475619) (lf 15772475619)) (lf 3260715)) (node (node (lf 1008911880453062800) (lf 1080989262411497512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979639883) (lf 1103500669115629636) (lf 58829979639883) (lf 58829979639883)) (lf 66527500509225) (lf 3391851))) (node (node (node (lf 1400971) (lf 1053936879865249836) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 14630469718) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 909823890879496240) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 132507192074417)) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8265096213702441074752) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 882806692101259286) (lf 53332690034767) (lf 53332690034767)) (lf 3162371)) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 134700241846294) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 8560289157077627813956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522881)) (node (node (lf 1351717) (lf 128654404042796) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 1071933686255829004) (lf 13624713357) (lf 13624713357)) (lf 13355938164155175485482) (lf 3506547))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 10773348921001831055364) (lf 864785691287486508) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906414733) (lf 792714907404861460) (lf 15906414733) (lf 15906414733)) (lf 131407411962059)) (node (node (lf 9887652990688889487364) (lf 12886007872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 16107044950) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 104465953783870) (lf 117112149942421) (lf 117112149942421)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 1080987064931844192) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8855464081656258527296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451359) (lf 828753601236353050) (lf 69825364451359) (lf 69825364451359)) (lf 3326211)) (node (node (lf 87971467526284) (lf 7084369465202851627036) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161584323) (lf 134701986676784) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 8560262142076933308496) (lf 61029942616135) (lf 61029942616135)) (lf 3227975))) (node (node (node (lf 1204363) (lf 9060401163) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 8855491092258906521644) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 891795198718820374) (lf 14027448523) (lf 14027448523)) (lf 15906676909)) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 1044942874817134660) (lf 1777753) (lf 1777753)) (lf 2023635)) (node (node (lf 116558702747780) (lf 981879282806915096) (lf 116558702747780) (lf 116558702747780)) (node (lf 532525) (lf 1144039658134208584) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 1044936279626416164) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 14966579355) (lf 15704342568) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1103503964429336596) (lf 14295801989) (lf 14295801989)) (lf 135805726941351) (lf 3424597))) (node (node (node (lf 11074084997) (lf 9060679704) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 119859653066816) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502259728) (lf 747687707224096804) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 132507192058063)) (node (node (lf 1187857) (lf 100061329932299) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1026920777310076982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865689) (lf 1044953869933412440) (lf 66526426865689) (lf 66526426865689)) (lf 7986798679)) (node (node (lf 48929945346069) (lf 123151745351704) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117039) (lf 1144030862041350228) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709555343520) (lf 1044936280029069354) (lf 123709555343520) (lf 123709555343520)) (lf 3244321)) (node (node (lf 123705863954589) (lf 139646433034280) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259987013) (lf 1103509463195516966) (lf 57729259987013) (lf 57729259987013)) (lf 66527500754985) (lf 3490145))) (node (node (node (lf 79174032212100) (lf 126452897726504) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 983112) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 1044926382142717990) (lf 5839151123) (lf 5839151123)) (lf 9372022478413690945710)) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 8855446061760190873654) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 8191075026037589147668) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1720444884563640382)) (node (node (lf 1286173) (lf 85766739132444) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 8855464099248444571744) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1071975470918910040) (lf 1876069) (lf 1876069)) (lf 3326257)) (node (node (lf 3422871587) (lf 131949449314344) (lf 3422871587) (lf 3422871587)) (node (lf 14698537163) (lf 1103503968992739416) (lf 14698537163) (lf 14698537163)) (lf 15638249700) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 94563771940908) (lf 125355869642914) (lf 125355869642914)) (node (lf 129755929673868) (lf 891794099207192596) (lf 129755929673868) (lf 129755929673868)) (lf 1071986469458690218)) (node (node (lf 95118293082253) (lf 589835) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 118759604944984) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1085498367650955440)) (node (node (lf 46731190509587) (lf 125353386246244) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515702) (lf 116556286296136) (lf 1515702) (lf 1515702)) (node (lf 140202833862875) (lf 972878685319921696) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 6375612447) (lf 11543085096) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 134703463071814) (lf 15235342531) (lf 15235342531)) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 1597587) (lf 1138712) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 12214517814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1044917586049695766) (lf 13893198023) (lf 13893198023)) (lf 69826572574827)) (node (node (lf 1433745) (lf 15704342539) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 139653278580836) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106603545) (lf 999907978054975558) (lf 48934106603545) (lf 48934106603545)) (lf 1728691)) (node (node (lf 47830836387863) (lf 589848) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 139646433427528) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 882806693175001126) (lf 53332287299617) (lf 53332287299617)) (lf 3277077)) (node (node (lf 8191210140627843104918) (lf 100060390408232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 1103500666699710496) (lf 47833655337027) (lf 47833655337027)) (lf 9076843046387410583718) (lf 3424599))) (node (node (node (lf 13221601413) (lf 10469212171) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 128655746220096) (lf 15771984035) (lf 15771984035)) (node (lf 15101206735) (lf 891802895300214820) (lf 15101206735) (lf 15101206735)) (lf 140203773485287)) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880016) (lf 100063611781174) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426767385) (lf 7969660049559096819724) (lf 66526426767385) (lf 66526426767385)) (lf 17114783927)) (node (node (lf 1261056276323049492) (lf 116554004594712) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 17114325175) (lf 1035951066443415638) (lf 17114325175) (lf 17114325175)) (node (lf 6778806339) (lf 972881985465417790) (lf 6778806339) (lf 6778806339)) (lf 3211559)) (node (node (lf 123708011454621) (lf 8053768232) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852101) (lf 1103509463463952426) (lf 48933703852101) (lf 48933703852101)) (lf 62129454227497) (lf 3424613))) (node (node (node (lf 1138699) (lf 11543830572) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 891806193835098154) (lf 14295916739) (lf 14295916739)) (lf 1657386792662138960)) (node (node (lf 3422724115) (lf 125351037157387) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 1080963974181027894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 1044936278552674324) (lf 120410684874907) (lf 120410684874907)) (lf 140204310257855)) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 8855473108646722584676) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603336999258325028) (lf 7969885260326791331908) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522871)) (node (node (lf 11476967587) (lf 11543314476) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 747674513084563468) (lf 15772377291) (lf 15772377291)) (lf 61030076801099) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 8043735273822407524396) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 999880490264281108) (lf 6376005711) (lf 6376005711)) (lf 16175177963)) (node (node (lf 10537246853) (lf 1106006) (lf 10537246853) (lf 10537246853)) (node (lf 11745452199) (lf 14630715482) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 891817188951375934) (lf 48934106488855) (lf 48934106488855)) (lf 974899)) (node (node (lf 10182981046450943836164) (lf 131950456012912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819259547) (lf 8053768264) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612367) (lf 7674728328156437577760) (lf 140202699612367) (lf 140202699612367)) (lf 3244301)) (node (node (lf 6375596055) (lf 12885426216) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 134705744773224) (lf 55531042021443) (lf 55531042021443)) (lf 108203214782563847118798886) (lf 3342667))) (node (node (node (lf 1409392645) (lf 9060401176) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 126456051843126) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714439) (lf 972862191034892314) (lf 16040714439) (lf 16040714439)) (lf 110620845065368920025317422)) (node (node (lf 1695883) (lf 983047) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 139653412798566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882121) (lf 972888579313958986) (lf 66526426882121) (lf 66526426882121)) (lf 2023543)) (node (node (lf 84023517438318590189256710) (lf 15301640216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719620923834398) (lf 1080980466318360660) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401054597152) (lf 972878685722574886) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424537)) (node (node (lf 53328528777241) (lf 1008911876090232872) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 1103489671851704356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454243941) (lf 3440987))) (node (node (node (lf 1105927) (lf 94567328481320) (lf 1105927) (lf 1105927)) (node (lf 3288703019) (lf 14227767368) (lf 3288703019) (lf 3288703019)) (node (lf 15101206673) (lf 765703205245239334) (lf 15101206673) (lf 15101206673)) (lf 140203773485231)) (node (node (lf 10805715085) (lf 1144014369366392843) (lf 10805715085) (lf 10805715085)) (node (lf 3691405331) (lf 1026920777310191670) (lf 3691405331) (lf 3691405331)) (node (lf 1835225) (lf 828753600296828940) (lf 1835225) (lf 1835225)) (lf 206716307161176)) (node (node (lf 10404368998033136959498) (lf 125351037157400) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833759) (lf 1080990361923141718) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 999907981276201030) (lf 15772459235) (lf 15772459235)) (lf 3457321)) (node (node (lf 1008911880453079196) (lf 1035951066443415592) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12101460473106039095364) (lf 134704671424600) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 66528037642313) (lf 3408231))) (node (node (node (lf 614411) (lf 94567060389932) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 131955623329876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 981901281160872082) (lf 1044928581165973546) (lf 981901281160872082) (lf 981901281160872082)) (lf 132507192107217)) (node (node (lf 5570224147) (lf 131950724382806) (lf 5570224147) (lf 5570224147)) (node (lf 135802505339063) (lf 105561169920064) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410617757850) (lf 6125039690877872898070) (lf 120410617757850) (lf 120410617757850)) (lf 140204243140798)) (node (node (lf 88521223397525) (lf 119857237147676) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 1144046255204139120) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307766132901) (lf 8560226106682844512324) (lf 130307766132901) (lf 130307766132901)) (lf 3326271)) (node (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 15906513099) (lf 972854494453497868) (lf 15906513099) (lf 15906513099)) (lf 1630363545429098538) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 30239724199971) (lf 8855419034664868462636) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731147) (lf 747680010642702358) (lf 7449731147) (lf 7449731147)) (lf 16175177957)) (node (node (lf 139275) (lf 15033491552) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 909834885995774020) (lf 65426780905495) (lf 65426780905495)) (lf 2007267)) (node (node (lf 954848892909928580) (lf 327704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752142490) (lf 1026943867054456904) (lf 12752142490) (lf 12752142490)) (node (lf 1144037465621479582) (lf 828753601907441700) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162383)) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 11953940559313576148996) (lf 1103509461450686476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 135805324288199) (lf 3260753))) (node (node (node (lf 4630683653) (lf 126452897726488) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 139650191573046) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62127843434569) (lf 936836692550746144) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735787)) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 16107110512) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 999913475613114448) (lf 66526963769429) (lf 66526963769429)) (lf 8121147447)) (node (node (lf 100065692762246) (lf 983064) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575583) (lf 8634103163766457532500) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 7674737338654227218470) (lf 123709622460577) (lf 123709622460577)) (lf 3277083)) (node (node (lf 87046200935750735069642768) (lf 123151745351720) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126457663250566) (lf 1103509463061299236) (lf 126457663250566) (lf 126457663250566)) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 1122439) (lf 100059182333963) (lf 1122439) (lf 1122439)) (node (lf 3288703013) (lf 15301640264) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 891803994811842598) (lf 1728595) (lf 1728595)) (lf 9372026984762366017710)) (node (node (lf 11879456905) (lf 9060401224) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 8265123229802647207990) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1044936278015803404) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 14698127515) (lf 1026943867054456856) (lf 14698127515) (lf 14698127515)) (node (lf 4362592289) (lf 9371972930014716657754) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 972891881070067792) (lf 15504007363) (lf 15504007363)) (lf 3309867)) (node (node (lf 1335331) (lf 125352379449384) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1103509465208782916) (lf 58829979607107) (lf 58829979607107)) (lf 132506789404901) (lf 3441003))) (node (node (node (lf 1663115) (lf 1053936877918584843) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 15033172054) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 936845488643768368) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 1026943867054456839) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 954868682172563520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 972878684648833046) (lf 69825498701915) (lf 69825498701915)) (lf 3195139)) (node (node (lf 720662262378037388) (lf 128653330300956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570617411) (lf 134700912934944) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 7969930297422576746566) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 55528088969251) (lf 131952938975276) (lf 55528088969251) (lf 55528088969251)) (node (lf 15906463885) (lf 675621317093015572) (lf 15906463885) (lf 15906463885)) (lf 131407546245347) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p25034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324711446988d211aa3f0c2891cc91f3e2da8dbe814f062c053415380e6054a110c05b0441021e038808682ab01cc0aa415780e6055a041c07101050f8e03b83e2876f01741db422580b60892111c05b044504de02c8136826b016409a43e180ee0f82042c0710109022603880888f93201c3fd47af900e1eba3b6c8070ed91cde40387368f1f201c3e747018ffe1c023a6c7ff0e991cb63ff872c8e3f203c38f46fd901e1bf23bfc80f0f1d1df63bf877c8f8f1f243e347bb8f921eea3d8c7c90f611ea63e487a88fb71fd43f047d98fea1f623c6c7f50f191f463fa87d08e0f205c38347d5902e1f6a3e0c8170fa91de63bc87ea8f7f1de43e047a18ef21e823c2c7790f090b663df82d88ed31efc3f447498fce1d2237fc8110dfd1a6e3fe869a8e0f1fdc34d42d98ed20b62009c70700251c0e38180128e031c0400946ff8dfe004a37ec6fd0025383e02d8e0e9bbf01f46ef4dd580fa3752214c065085115fe359857e8457018c115422f80c608ba116c063045908c6031823084a301f4128448d8d6a12320a0c0610281050e0308142813b01e404e413f80c204fa09ec061027915f6359857c8b071acc2c145818d661602248c6b50921122e35a848a891f1ad4247410b80f6042a0b2c07b02c90ef603283bc877f01941df4db7871636da741c04903b93a062b180329cff101436e4211842239f631286dc9cf7035c409c0791b3602723b0c62904e51d663b087588673204c19c4e79834214ec0ea43c180ca0f02370c6e10dad39de30e82749ceb18fc37c47758f7e1dd23cbc7790f2d1cee3898725901e1cea053c0eb028a04d2033c725014d010e021805f00cd36b60238dac9cb7004c72d80829ce7039c738c42b0189396e72d87169cdf369c0434e6d81be01ae02f806a80db0124036472f8fce1cba735c66b0891383e1418e0e8f2320443c84e6980fa0a3c0624e67858603123b2c0a70eca04da1f9c07f07e539960c980731cc926261b089889ccb03cc17481389cc702c41674e5f9cbe0fca730c7990891397e01280c49cbb116406247298e52029a72dc7ff0e01396637183389cab122426c444d8a5a113238fc71f014d085e10b82229027395405347f990261fe434d4e578d0e0b3a72ac7250ee71f9c3b94e158026029c70a86fe8ebf1efc3af4e5386ce0c4a728c061035604f23c1c7ff0f05393e0f782749c9b19f46d447898ef21e2270fc3670cfa0b3a6d3ce1f014d08360f7820c8e431c84053444d814e11346d3871e9c970a543444e4981b20b1a09dc061035204ea723c46509f6138a722c4fb16d1390e231847c847f01d411f4e418f421de438e47098e121e823abc7f50ead1c3623184c70e1938fe6e685329c7b1ae436a4e3b90321ed640987b49c7314cc6e686d6900b201c40247278e4e029a3d2c8130f4938de0e783749c6b11543464e338d86140c3744e318b72368240ac817102a380a717c42d0189387606a8e1c9c5b011c6e24e2b80be038403547518ffe1d42034c05f008a01a209cc059014e1d9409c4e2981ca14fc0ed4e27808a077238ac8110e2938960e783769c4706240b58e21814e021470fc71f101e1c4a70ec07900860272384c0a70e121ca2391c723014d1e1e3ff87869c3710c4292476190221d8270cc42701891cd639a80a68e671ffc39947658e661ffc39147358e4a1cd409a47058e0a1d9270bc63513f51cfe3f3873e8e7b204439e4e1590221c82709c0ad058d36d603f8db48eab1c143aa4e1190321f7640987dc842f1d5405387050e4d083e107801b042d383e0f282208fe71224091470b8e161fca706c6b90dce382e6ca86d280cf03540334e0988761022703c4350a49366635c8d989ba3191437a476f8992110c2eb8dd08e1f1c3c3b7470d88fe1ea436b870d10151c4638888149c0b02442084e038d721ba2388c71110021b5a700c6b90dad07ce0f980329bff14cc23087c51bfb1e9c23f4dfb8d8a1ba26fcc46509c537de231847e8ff71fec34d4df588b21a323d3c8070f4d37ce2898de48e731c3439c4df18f461ece40b87b29bdf1ecc40b88009bdb073c2a34deb8d361edc40387fa8f57205c3d54de9863e0c8417082509bcf0dd46f2c2c5057a03126f1c6750db9378604881cd0305377e0fc829b04a137760e580910305376e36584b51bb304c42514dd78d3e1b726eac29704a11e0631283a5081111ae231846b073a004c3c0880f0df9374e30d83ef081137463698dcf8a62373640288070f890bbe362832f05dd372e255846108f9372618f832300fa07bc14c82509b8f0d0418f4dc580be01a26e1c0ff0239370603f842f07160fca6dfcdbf197a0f2c6564dbf9b7633041e68caa9b7b02c406081d49b770f541e48cb0877301941dc47358fce1cd26dcc0b7017a00ca0f9c1f103e61ac26dbc065085e0ee26dac43107e536ce3448691052a36c621c80c49b5f068428e41dd81ba36aa0ebc1dd015a075a6d6c05f01be019a6d5c05f00cd36a6071836d059d369e40787988a3f1b342f043bb80ca0e0c1dd451b8a3e030428d442988520ee26d2c6bf099a1b5a6d1c6a10db9368636a856b1b3f200c3e6c8130f9936763508d9b8c521b726ccc6d51b2f1b9c6cac8011b27205c40a4d918d7a12ec36b410b821605926c7c5dd09921b626c6c6bf0dad11c623784710065362e27d846509c1) (q (ReplayFast.packedGroup 6 0x3f7e21b83c09fbb19442ae85a88f2b1b3c37a476987c618dc3b4879498e3094c12c825118e1055e26f81569cb306641468e589fb701640cb87269fb3035c0bc809c993302ac054838500a600ca19bc6df0de232641b083369faf074422b854491ef1af435f86b715b623dc5a5850f069e1bda47bc6bd0d7e2b6c1a788f69fab115c7e8ceef0a8923de35e86b70d7e1aec5ab8adb0dee1bd428a85130cb6193c16d84db11ee23cc18e80c508ae3f4412880930c523f4e765840c9fa300b41138fcf827a0c227e6c84d022222427e5c063045a00a40624fc98c8a3f1e36686f29f8b1aec3694fc387323f062a685689f7f1b3c1a286f69f7b067c7af4fbb8d721b4a7dcc3991e493ede1f7840e9e5b18bc2a68f2d0be93ed627f84e09f6718b42a985f49f6318a404d82749d1b01fc03e8e8c9f5f1e3c3f84f9182223e426e8c6cd1ba13eb6086847e8cf719ec22e4fa380fe01f410380790056005c30d8fa29f5713e431586f88e1f185c3874fa98f5211f27d3c1230309185630986150c2e19927d2c62b0dcd3e6e3108f9a9f470eb42074fa18c561bd27cfc079002e01f4014821304ed3e762e98da09d4701e403e82c11d453e4e03c807b1f2518ee31d87690e4d3e6e03f807908aa10327ccc54d0ad53e5e03f807b0a1e13d27cac5d90da93e4e0e781829f1b01fc03d8f8c9f231184257847e9f1f01e403d81829f1b11b427b4f8b80f2005c03e80290dba3b1c13b4ea38c4609d2387c07f00fa3a8a178c6bf05e21b5c387880c9f1313fc2714f87816a02a41654cd38c7e1a320b7c16f19a53e1614b81f5045907de0fb81f90d613e0e35881f906453e066c584b309f61ed43e185329eff01d413d87268dfb016c0f086fc9af3038c1b682c69a3714ac2978cbe9a333464294852f1a3534666bc852d1a313df636086e69ef7038c7bcc19f01893dde1fd86dc9eeb038c7b9c1a101893dc621b83be9edf0a3c12882cb0c2e18326a6c36d06d2353240ac81510013db623184e29ed7367c36a456f8a9a15ba7b4cf5f018a01ec1914e5b9dba17da71dc67118d31c2c4044bfd80b201dc2f88bfd196631a460d80cb006e09641be81e501d6396a34bce3b09c50bce3cb801285db0bb434b82f29ecf137c1f04f658e7e1c640424f63832203cc0a94f6185260b1a7afc07d053203123b2c0590ec93d762af8f5b8da21ac27acc2bf0c521d660498274856709ec1598759047d3d5e31285809eab068c08181429e6310bc7984f538a621f0c3e287a5100a120c23f83c70d2a1b4a7a8c5f71e9f0cb47a6c23d06390b4634986e485930b4405782c89e970cec7a4c2db06393d1e04d81869bff37fc7a389ab0b9e2ab27a3c5d90b96268a6ffcabf1352174c55544a9895237fa7a2c54b0ad53d0e23084a908fd3cf62308f3c9e8312a479fc5031c6614cc3e3881e9e7b12a4719847f0f4e206a79dc5d30da5049e35c870c8243049c00c81209e7318bc3734f3785320d6279ac46d09153cce30b86dc9e630e2c1e04f2f8c4e1b72796c5691e571e3c3ef4f298c3a1b72793c46d09193c963d287cd0ad21a6423e4f238a0a13a2790c46d091d3c7e35986dc9dfb026c77e4f1d8c561b9278dc7db0bf53c661d285809e2f09241914f158c5e17e2789c6a30db93c460e783729e1f0cb418f4f0d87de13c2785c7c30a613c262ad803289cb13fc2724dfd9bfa1eda783c8030dad3c163598e7c9e07057c2794f018236123a2acc55b0ab200ca77fc4bf08fe11f408683951dfb061c20881b1087614da77dc46d09e13be603b80750bf1399e15d8e669def1bcc77ac69d0db93bce326864b018a3bbc22d85449de319340624eef839a071c0624eed8c321b72300c6610c021b72775c2c106e93ba6124860e9dcf092418e4ee585821a32771c1ef04a13b8603b80751da53b7e2fd86d31dbb20143ef4edb8dde0c7a76cce471daf1edc40286d69dab10ac22d80c49da715342fd4ed188c6139a767c07901ae0312766c38307713b2e1f9838508213b2602882129ce306840728e709d8f1acc1094ec58aba1832761c7750665395e14983671cad3b0603d85130a1e031401081649d7f18a42074ebd89d6042a737c2931d260b2a036c0df00d9388e0ca82e902691cb61c18e22840f186473741178e5a1d343808207022d3a062b28e809d7719fc1674eb98cf20b3275bc6b50db90e3e03c8184871b0e3c1c686b09d6b192c3794eb38526038c1b582c69d631d441104e5781ce395a757c4170e3d3ab61c184289d57186c3094ea9803236aa753c5570af93a9630b8ea38c7e1842750c2950cfa0b2a74fc6850db93a761ac8e9b85b60c8a74cc62304ed3a5e19f80c49d2b0a4c0d68e729d27188436e4e91835a36c2747c6650cc63a362ae86129d1714bc2234e898c820312743c1bf010a1c543a24e85870e0eb2403c439100d36c61508db09cf710d41df4e6f8aae184a103c397040d399639687169cc3185c3094e23886a0ee2403c6f1100d36fe29781be902f1a0436e45778aee1b72408c4070db9203e38f8e60900f0a8433247ff8e5e1c0a137c26f0db91ff62a58da08ff71e6422347f78c361b723fac6f105420d623f5c0f303121c4c392815287130e0c1d6438787120e1c35847e98f8e14c2183c04b02fa39ea17fc2ff0d520c1a3aec75d0ee60cca3f3c0711cdd085e02d821688d7) (ReplayFast.packedGroup 6 0x2084423883710921af471e88011b261eac37486e509420a24174841908ce1cd22b4c025002a18941d6448789123fe2241c6250bd50e0601280151e0a0eb20f4c4d70256242402f83810906240c2e281e9198d120e48480bd017202ac032805f11da3ff425b8523198e3fc422e87ce87030e04241812b1212004405e80b900c2017c2da81e9198a30ac41184870ad2240c47685230932127c46786d30b6a1ad4032806310061f340a785b30d62193c16989050ff215341d289008ad30ed44764381890604ac48480bd0156018c02f88e70986318c1c08ca307860f1c1cc8cbd198e24042bc845c870304ac48488e70986017c662848300ca009400a8395075a15a43e783810db115a6031805f18c602f4055845d0ad215e633d85df1066240a2b4c06300be318c66385b10b16240a241c12b1212019402f848311ce130c26c8cac8907135c24180bd017201940f48d831cfa122a241c12b0022019402f8483091207a465644839212019402f88e70986395465641e9825607a2211c06500c6350446f8d3e80230044032805f181d0e06241880283d320ec26789088023017c60b812b002212c426b8c148023017c0318c0500c22ffc60480570ad230040c58577182a14e46099005202210541e583c301a200441da8499093e07a41c0837f00e201dc5f683fd18210e0602f8063180a02ec055828b051209f460d8c0b1c3e301a1bfc18b00ce1c9c3a4875506fd07a602f8063180a07840f481e718061f2c40085790ada1b4c487437f83160894172813106220d6c0e141e783d2079c383401180be018c602806117fe015c41388f905ce0dfc14482e90e4604e43c3801101ea03dc1db85930b1e1f121bfc05f0846306a173c59105161c8c3c383b700220e041bf813905d60b9c3e2c6d30e6f1c1c4004577829215ce24b88368ad314ec29e8535982a0f2460944239816366437888fa829f0e542a485730ad22402095c05f0a4e406c0958c131fee017c5bd86dc8257149c80d806500be04ac6558b8f1fdd04ae810812b2036053c21185770b2214d2211c62b00ca018c2da85870b5a244c2ee8866829f02f4055805f002a008c211845d1722314465e8e5519420f1c0a78cc08847017c39b87c51caa13642118cc110c30f1c65047c580be32f45c98fee8e6f017c39b8cbd0cf6332239bc05f09b21ad440b8de3198515de05e80ab00c6017c5c18c611ea6319a29ad01b025602f4055805f0aee14d422e84d7197915de315901b00ca018c2d68dce8a6b017c00a802311d62e44628814f8aee084a095d01b0256408429a87c5100a1cdc0a788291b1e211a095c86102563fdc65a8eb709b132d602f86dd172e0f345c94c359fea319a430c0bd015604ac22e902d10c123ae8158ff890c302f4055812b08ba1a1c80d842310c2132425e88ea90c3018c02f8c63190208cc4304823817a02e402f848b08da147466283c51949108e7fb8eb68257406c02f812b204232f2095c05f203632fc5c884a71caa32841bc8041078e3304211812b18fe1d4e36e8337817602ac34185eb0c4e0b2a095c06100be30a40c5806318c2078411980cf066e04aa211c05f00e201cc4108bf5186a06dc0bd8822825709f402b87210e4e085c37f87550b26163c07a80f704421c1c09588010da6211a19bc06300be318413e80611852062c05e80b900ae029421183b30836330c1118cb50e9e1d4c37f877301e630d427683370a4111ae039846aa05b1364815c6b5102d3b262bc8ec89b9f373c48945b1817a02e47f885228b5b16c435285aca05302e4813c0ab03b5373e6e786d89a07062c6814f53902e1172430c8691ea621827f4c5791fd139960b98e64a04b1ae4372502387de183280dd01b204313242658846a0370194470805f122f135c65648e98c52026c20848e188860f241e583c32036245c36c88030f4a23844748dcb11e539f6236851c91c3238480d8e7ca03f0da40ed4e7d8d6a39f42f548e18886406c48b83cb07921b6440587c70786017c663900f194e39544708c189fe31b347f8501b8786406c02f8b8d1d2540761be83e0a037009400a9017075a40663598e928c77018c02f8c6300ae3324419828b0c75233e031805f18c6018461586cf0dda1b343778833119e326a80bc6211d6d238647081450a65405640581b10f8e14ca732c0851cca0452468c8d11195404e032805f19160f2c649501180ca017c60c83cb181d403e032806100be30bc1e58c26a01b019402f8c45079630f2805c06500be17241da8cb0a0130b041bb50078c422382802c06500be303c1e18c0c9ff7017c7fd500380c2017c61148d188862342095c12d02563852467c2e9119d40061e58cca9fff017c66248e19076110c42148df80ca018c02f83c918bd20ce032805f1992164465644b1896220cc47684cb11bd20ce25a84b911c112c641d8833096220da7fec06500c2017c6628c2d092e32ba7fdcffb1812018402f814518453fee02f8c389ff3008400a81229fef02f4055862108b93fd61198c849fe7005401186250c5208527f8c06500c619142d844838f4a120a7f7c0bd01563a4c22e4ebb817602ac75d4fcd86820dd2416cfcd10593fb60318061069e0b6c1844feb907e20cc1da88369fd300547f3c023042519ee05e80ab0cf5085e13e82169fcb0b6c18f4fe3834604f27f0c0491b89))) (q (ReplayFast.packedGroup 6 0x2fec06482e6920b003c27c81b109062402473c27d11cd240647586dc91f7018402f8c25078630a2430c3cb10c123b602f9005182523ae02f8021002a1ad40918b7a8907120c2a242e780e207a4243800f0936108446f84a700be015c5cb8ca70786330436e88f905ce333433b88f30db231a433748e7850631aa340c06100be2df461283c3078e30a43408c2e91bf121c032806300be317c62e83c3078e3184633805f00c62e0c340c6dd09071a04241487784c2021a429c53f1fed1fce2da85c50bae174441f8843107a187c2aa857c8eab1e34423870990121b622c6c49b106d121e0f48021002a1fcc243805f0b260d7c60944879e0a121a225c7090895121e24383cb00be3064007806117fe126c2c685931d2623ca243c06500be121c607458d8cd217aa110c1e1044103d633e80f4890f121c0f445358c660cbc7be44678d7a1b5a0f4c00f09f2018c030805f004607a429a88c908ce214c21083b310ee320465e8c2b18c6034c13e83c30936328c4138ec91fb6314c3aa81e1046608841748c9b0a8202e4055901f0b1921de27c85410961214e032805f09f201846558cad184e14a424a854111d914d60f4800f01760194030805f002a008c4298b93190232b4615849b11aa18a430d840510ee094429a8bf691ab017c5c986dc90a7003c0f480bb00ca018402f80150046214c5c78c7b184e125436e86290c36101443b82510a6a2fca429c05f09260f1441c885318f2017c05d801500461b74314861b080a21dc1288bf10a6b08443c341e980ca017c0f48467181e2dec60a83c506be3032233c06500be14d460741e980ca017c0f488c91916323c5c483c506be32220f4c1e9001d0ece032805f0f9e0ecc1e48cc08847126c47985d711f107a623384f90dba07a42a18ff7084612c42c6c06100be310465e8c2b0a5a126c47644239fee13e4032806100be30f46568d1b184e125447643b380ca017c3e78cc683d31b7405d80b901560db40ed85411d3e004631482cc801f003c0f4801100ca017c2c687cf11920ecc6568423195632c41e78c9d00be01940118ec9189e01846138b8f195602ec02b85470dba18846d48c7b1eee101c31480d304fa32a45f984130072098424bc8d50fcd0ece464806500be1f3c05d806300c2015c0118497172630ac6318cbd198e0f0c6518ec918a607842a386dd0c4236a464084070c52034c13e823317ee00e413083b311ab20ac0978876892f232402f806107920f146148ca1092e235246dc8151c79235602f8b910176008c2a386dd0c4236a463f84070c52186c43b8c7117e92326032805f1916323c1e48c8c8bcb188c36e458d83d2003c2c6883910a61792433c27d03c209841d9c7e7010e0ecc38b87510445214e032805f17262e3c1e28b8c8bcb219c22a853d017602ac032806100be015c01185e5195a30ac6208c531946062c02086dd07ee18a430d8405196e0b2c1288bf70836320441180c90f0e1f9a2f2c86708aa14f42f286dd00be0194627806318be02ec05580230c52186c20282cb04a22fcc63d87870466214a2f2c0bb0156018c030805f078a0f3462e8c251876313465381e103161b741fb86250c52101464f85e505962fc403b841b0b0a31e406488c58466085a433c01500463fcc76386dc90731004419c5930db9208e031805f04fa09ec62b478784b2098462445b191e6236c15688768b27009400a86b50d660eb22c6c05f00ca32bc66283c5194a0f2465f8b9506bf100436e400f83d20044032805f001e14e429f8caf1886163466583c706bd163602f8b950b1a1d4c641458d80c2017c616818b172a033c2438ca50dba017c0318c6504fa019465780bb00ae008c1fb86290c36101465c825117f2106c63a803b0af309643f3435f890e329207ac0bb01560b3a007c011001e03d41af83c300be15e42c6858f8256329a2c6c4890ad1119e010801508cd15e601080151d6e048a233c6b502450d7e02f8b910dba003c02f801101ea3304095c62502550ce6196833782be3f92095c6210bd503d602f83cb078e121c650400f8022019402f8cab001e0f442438c9c801f03d4007805f00ca32bc0308c27094e02f405c85250256211c09880f711a904ae35e86d310021eac2508465107204c407b88c881eb003c02f8065191632bc0318c5f00c2309c05e80b901ea0b941748c970a4a0d0418640f581ea231407bc6cf1fd903d605e80b90a49003e02f806503d232bc29d8c3d01a20184613818b00c6317c02b850f0af204ac47c88fb0d7238f440188011b261ba4372828905d2106409c8723001e03d407b87510ff21634112412b894e017c0328061184e018c62f8011191607a4657853b187a062c0688cb10a1e119c098812b11aa0c4c02f8065171e008400a811d0dba0cdc19d8e368257017c0328061184e129c0318c5f03d232bc29d8c3d0316034428784670d7a1b4c4008d9300be01940318c5f191604ac144827d192e394c63d412b80be019465781e90a1e04ac37488be8257017c0328061184e04c4657857903d2143c068818b002204ac02b835f0672019402f8cb1171e106421f8cb31bc624621afc05f00ca32bc2bc80d10dca10641af457980ca017c03b8073195213b4619435f80be01940308c270316015c38f874300be01940308c270316008400a811d02ce0d7c0e0446780ae) (q (ReplayFast.packedGroup 6 0x514620802119460f0c65e812f03b614f4662849b112d04be0868fef09220f5a010c05f001e05146208b9300c6318c0a7810d017202ac10d8cbd0042076c1b48c9b05d21b7403180610ad2188424688d10d4e1abc1844021801e043402f81451882086c5c980bd0172008409781cf0a821b742b48f27091a14940b286af1b8d04be09c805f001e04340a781451882086c65e84150766018c63180bb017202ac02b81d302ce235448085690c423204246827d01a6367420385b117ee04bc03880371c41086e02f8b9306bd053e007805f029e086c8018147191d086e02f80611846003c086814f1ff604e402f88970936324429d84d6829f017c0308c230272163410d805f0272087c64683c31912404c1e588c9094e018c62d806500c2324429d88e11212053c46582ff065a236c48586f10dde325418285910d5a16cc481414f9212017c64880611846018c62d806505d20bac64388db0da6242c40186f10dde1f3464a85911206053c2d9421b80be087c6468139082a003c0308c2301d6018c62d80bb017202ac02b8c391042062c0688157107610fc3998e23014e04dc64382e50936324410d80670e92070c0df835b02ce05a41ac8ec11861086e02f806318b6086c414443f80be0184611818b00c6316c02b87470e4606fc144828302d2321c33b8c6c843f017c5c4843f1fdd04d601b807101d6062c11280c90e2e1c4c39987010e3e087c09a443f887e04e402f853f0a7a323c6488493106d10fe02f8061184604e461c8577106e323c24d8539192110f619382b487af073c41643b790a61b72008c6210021055e29383d68273019402f800f00c22e3c6458c2701d6055c09c8c3d028a062c09b87330e8e0edc21e8cab087e0324479443f8a4e017c0328061184e062c0a28b8f037e05cc479443d8a4e017c0328061184e062c0758145026e1ccc3a38b8f0156005406881bf02ce05cc4098bf287af14b480d422582e608920f2c07503ca1bfa112c0c9010904e6032805f044a32b40308c2701d62e3c24181391fde32aa09cd02900be01940308c2706d2325c0ca806318be0db463d827d05d20f5c069843d02721f840388c3302f22fca21ec05f00ca2e3c21e843f1d26241a241c06500be08946568061184e03ac1eb81cf06250f5e031806500be317c0308c27017202ac73c81d303aa32bc1b683690a7e065c63d8c97195609f406982e9082e209c09c42cd821a061a112c05f00ca01846138147106d055e007805f00ca01846138c8b076e0f5c6558157195a36ec24a83cf195e32742a3806300ca017c62f8061184e2e3c08680bd017602e405580230dba24042b48c7b1e4e123413e85251b3a186c7bb8407044a09446548bf3032a06446378c97186609643788ec110fa059c5fe422580be01946558b8f021a02ec02b80230a8e1b74480856918f612340698d9d0c363ddc203825119522fcc6378413006e15e20abc05f00ca0f5c65583b7001e018461380eb19162e3c2418131028a04bc61e853b195e1b74314841700c6019402f8c5f017602ac166815704fa0a241458c7b1a9a3ae46594157890e018c032805f18be02ec02b802300ce1c8c39f87730ea2089463782510c0a180c6548cb302ae39646198319192d121e05d806500be008c03a807718de32a43028250859b02ec055806500be034c63d862106da0b32112c1e50506383c1128585201617a430f85e68907017c0328b8f0dba211c35e806500be02ec01186210c4a18a430d8843107a20ac42082510bae1534637825b1b410f660b98e8687af0edc02f806500c2309c0078483187a05141ec84870a7232bc24e805f00ca14e465784a70876211c032805f1962018c3f985c50bae0e5441f884307ae16b47f8878b0f1a18ac4248d9310121b84373448780be019465684b7108d0f66007805f00ca018461383b7090630f40a280eb021a0f6465684ab106a12442018bf3006e032473243d98b6a003c02f806500c2309c0a2843b094e1d541ec448380be01940308c270a7a14fc657849519590ede02f80650962245a183c06500be07a60f48c9d19560f4465841e990c2329c1e18cc0801f07a400784d685cf0f0c630400f890e07a400780bb00ca018402f80570046149c46f82e711e223ac1db8c9d187a309c607853f0dba065c6558307082e0f445f98cb100e200ec066890118f609f422587e70cd6094c12c8cb318de180c12843b791d6017c1db8c3b0a7e1b74430858e876f017c1db853f078e311447584218dba13e424143b7878e0de41e1842111d6149c05e80bb00be015c47688fb187e33040cb849b0dba0c1c5fa890118fe1ca43c487bf076e142c2c285910dbe330c33a866492031a0c6d4472980e209f4065872891e30b9c24381e900ca017c6458c8918720f0c29f8c8c8cef0c6461842e791be121c007806500be23ac1738c9d11e232c4032805f193a24045f9803b0192063c0d884f90a8a205c33b86dc920306c427c88f99cfe1512478c06500be0f4465588f111e739fc5f948f180be01941e88cab031e032401d86dd0c4219de05d80ab00ca017c02b80230c52186c1fb8251195231bc20e82830fce09641658c7a85cf121c00781b111be13e403280631202151417386810b6a162c24d88f111f216b42eb867711e50b9e007890109f206c42a28405031e018402f8905185e) (ReplayFast.packedGroup 6 0x107c3b44497834e3b020cac0790329019630e8064892700e443b4487819a0212149c2931ef5120e2328f228273104c09c412b834e04aa21fc1a7028d018606c8060844b00dc112442382063f8a210c5b71e89101e1978dfa8807069c75e43fb8c12377a1ecc5530bf50f5e0af84f4876f057c1d9c4f30d5e0c8a1d8c439053603121d7c6a906390e1e151837487030e0443d861910fd0e06313861d12190dfe40286d486db073c2a2416982be05a21b4c2db06010d8e76b8d8a86bf3e5435f8882860f0c9c4384305918218ac17bc3450f290bae2de82031e890b9e1488230851700b400c821285073b7436b421f8aae18642bf421b8ce631a436c421788660a6c3058660842335746b585f11a8d05be1958a00814f029c0b78d0483cf308c0a48c38837f17340df41e58da215542d441c3998236ec66341bf8bb6175c4ef41978ae23ebc338419580be03546d8416988da13ca0abc6b1070e053e2b08032829b1ae470586e482730dec1f0412f8b363f7a096c1f51ba904ae21884ed0a41045e30d856307da1832078c96312d6080c4bd40b981c60b1c2f282ce81571974061865e80cb0924139406184d2015e027809c807f01cc07981911c2900f601f8116804312bc25a84bb167900560358dc5016200741dc400f82720054007806100be30ac1e483c5185220e4612400f801e018402f801502722df436e84010d01003e00a806100be30a4807813911f6003c7f48c1c801f018400a805f185204e447d8593201e003c3a98c2101a60f2c20a8063183e129c02b803d03c208cc4148869104a218c13e83b5075e1af410b82230da61d3c400880b0dfe1eac39c80f1029a063c2514015801e04e4010801500ca051426b84d50d6a02ac183812b0db902ae02f843b0a7e14e46218c3b078e108409740658042135c42385271042005401084a70272003c086806500c6017c3f988371fd6135424d849f091e1b4c35386ab101220042d9870b1b2618ac37288490c8a210c337867108760f0c0558ca5017214ec61d4015802a04b42c983a51d2617aa096c4d50041005600a8021027204b42c9812f00be20cc3108401187e135c29d8423197d04be02f8cc1076e3112096c00f028a008442384d5002a0084253813900ca018c41b83a51fd6126c24f883d0b5a174431586d3101220043858d930dca21247f8866f1085045638886e4802b003c096814502ae03440c581390796164c02f8115002a065205cc14504fa02e208ac03707b100560108015074a135200ac00f025a0514010814f108e055c41080d102720f2c20a8593072a129c0758025002a0eb441e8479106e0ed41d7849f09321b4c40188010f9a04bc0cb803d037e05a437e872b02ea04520b4c06300be05a20dfc18b0b26018c02f81bf10222fba0dfc1e11189065e031805f00ae311c3a981e7189609f41bf412f83fa15c2096c12d02720f2c2c9805f025e06564088bfa825f164c36e86210aea17aa096c1390876008400780eb029e020401b8381032a04b40df853b019a020403883cb082a10ec05d806300be015c011840d0c52186c128812f18ce32ec63b900106fa0a0c0f281970e4104be03880bb00c6017c02b8fe91202070c62c8c8318fa31ac473819706fa04ba0e1c05f00ae208c3c38496825b164c00a8023038640a41b686dd0c42401c10d8629042217ac06683cb00c6017c02b812c843703341e5806300be015c2ba857b025b319c642812d18a9070e040843b037f1e0420686210bd640320cac3fb106504b60f0827d046621dc4338717025a3ac20b4c75318b102e6068818b01d6015c05c83630385051e2768164826b1ad4268412f83ca1c8207ac23f0ebe3dfa05cc7470e861ccc38f83b1026d02ae031805f05ce3172053c17302d23342010c00f004204e40a385728043003c075813900be00840978c410316029c20a83b1083632f409b8cb70e620fd438a8ca3007e08941fc8bf6814f008402f800f025e2084620806318c6053c09c8057014e0b941748c9b017202ac66383c719460fd42018cb717ee0df409a40b980be310465e81570a8e20ea055c18b00c6017c63180eb017a02e405580571cae320413e80cf00ce1d943a4849b1ffa03d422e867b0a4619a436f863a81eb02ec05c80ab00be149c0e181bf06b6059c0b483591d8230da053c8210316017c0318c6301d602ec0558057014e1cc407a873501a203240678cbd17ee32042018ca306f200fc1e381e5198e31cc3438269059503d6031805f18c609f4144828b1902326c66483671d7603d41d9412f8042053c09c800f00be04bc1d98cbd07861054651821f04360bdc182819505d6326a182c0eb00be015c39a807100ee2fdc1fe8cb685ef017c5c980bb01a6320448086dc85d7053c17582f71fda017c09c812f197a0f0c651800f021a02f405c81971ffe23542b48f270a490bae10d80211061086e05c82e5029e003c075802100be04bc65e8139082a086c05d806318c60ba464d835905d60f0c6518541119e1fd408680651fd623542d985690d561232175c0b900be003c0a780eb004204e40978cbd082a086c813421f80c6017c63180bb04fa0a2c6408e4d1991086e031805f18c6015c1b683691902326c13e80d305d206544108734825f008402f8b9302723fbc02f853d0b1a3312010c05f172604e400780b90156)))) (q (q (ReplayFast.packedGroup 6 0x6fe4238603068208f41ed858d0cea06fc7e384b10eaa0ca44c0898312f625f42e587211f6506fe3018353068208f41ed862b086617e41f988430eca1f741c280930fde104421d866f037e1bf2423c60306821972421c3f3004a3d7a420c32d02a20c7a41fc7dd107b1fbc337483b8d8218cc3724839955e29ec3af8a6890670e64531483181ce0b3a416c329148d15de3178635156506be09a8577035d209e2318fb4904b291c5218a4914a62954408c4631f6a1ae441947cf88fa12841e185308aef10cc1f28451018202c405e88250c7615dc0e985448ebf15344088fc28aef1a343af857683871f3c0e148139b2638ca3afc26908223c7c00c83ac85e325ec4b182f11da11b865498a9f15762af423184bf1f6a37c423e457784d2104441282451b8201fc1ed803302ca0ea40248241047a1b7434486a30d3a1a7c2da85e7063e16cc1ac82f509a215da31dcef51d69163e54c8985151620ec561457587320e46792880285e31ae42c741af826a06bc1f983850726099c2c08269106e009403f8e67104a08f41ed84111d3e079c33a883d102506be09a83f3070a0e4c0d786b30afa16041368817082106be122813507e6007410981ae83cf0d4c29541af87b604d441283f3004a0e441c98385005e007409281e704f20fe403f82410126031417881ae88f711ec2318d8d1bde3ed218aca9312fe293c54f8a39107e2af2178c5450dba3ef441341af84f2024c11e81af03623ef4295858d0cea12c431d832912ee260c7c08974835f0bc40d7832d062a0d4c1a6830b0cea08f42ba875f107a1ac435b859308f61b842a685fb06521f7c4c18963100a3cea370ca8f155e1b844bd475f95262a7c4d38aa915762af427f85d311b50bc611e812903520c7c7f2852b05a60bc2370c1b909fe3442178c6750aea0bc423d8593865225e2178c74f0652260c178896c8aeb292c524847b0ae90bc619782f083cf04d41f9802f070a0e4c412823d02a20c640b2819b03ce09a413388370b020e141ed84110d0e14ac4188a750dc22a7a2c7cdef1e7515de33a875f0aee15342fd86fd0fbe1e3c7e141e7826a0fcc01781650336068c056831b003a04941c2839307222094122882d04f220dc41c86b30afa1ac46d588170b261b3c18584d103ce163c5858b3d12a2133c647458f8b1e323a0f3c84103ce323a420c47b191d20e641c83f2906320c441e8817065225dc4bc898312f626144b884ff0ba235f41cc8972907f13fc0dc832f1a2920f6268832912f225ec4b8897309620e645ee483b83723e02386c1110e1920e600e82128aef2a6c2bb8936906320c4521483788aa3b2a416c13507e605441c28393104a0f6c1368f57105920d676888339bde1b52416c23d0cba19d4418832912ee20b44bd4831948e292c416ced11053153478d87b8904b090403f82c10fea0fcc012802f070a2094414882b8dba104435184591d2e0c7a414c2c10fea01fc04980c50dba0cfc413c6a3063d209618c81651047066c1ba47f588a210cc34641358fea04d2410c2991faa3d7a409ca49096218ea408cf2b0bf51fd60af8d9d09e51fce40a86d68fd30ed42ca47e18aa618d42fe47bf8c5e172c0a6478d9f761b4c3c5c6bd15151e261cc8dca826b04d43c3cda309e51e063178e0c8ed30154208476593020ca4528475f953e15dc49d47559496294c5288a450a9a172c35e8ede8ea729244b78a451e7a05d47a0474f930a0ca452a42838416160209ac28302691d1e4028e3c8e872e9c5d286e317511cd626a85408e6318cc7be449f83360312141c3e707d608f403f83db02c60c6412286dd0d3a1bdc141849f0066115c04985450822038c39842838d66228c45688b9112222fc2a686b9112e17ec25682828e63015413c458d92f20ca4524452b9dea1bda0f3c1e7128e12ac4aa413586321b7434e86f70d6614ac1f3807f026a227c2c6849e826b1acc12281630a5604d41f383eb00fe0f6c2088395113e127c019805504f20b0c54d8a9f154a2a846ff8f2c8dc32aa453186e10ba22aea395c8031f751ca6007888c8e433b747e247179e5615aa37fc4bd097e2c9237ec97106522902370c97f149e2aa453181b90732347234cc28f059d1a063d287dd08fa1a642fd467b9dba3c5233bca4b065225ea33ac9730652290a32fc5cd1f8519764bf8329149d18ee5208a4b14a617442b446038df21bdc36682168be30c3c1b945b181fa04922c9c68d0d220a6c2ef86668b1f079c4a984b3129d15de2608c8e8a5704d41f383eb047a01fc0b18319048a1b7434e86b30dee14ac24f80330aee163607084590bd637fc5cb45778d66104402a827901c60b0c2f58dff17622fac2968be48a571acc1ed852b0876224445188bf096222b444b854d0bf6140c3f487e28a57164c208413587ce0fac03f83fd07f202640498135113e127e1208161018904d609a807f02c609144488032826b09a40b181250dba127c09a45298536198a24fc319093e0dd209ac16103b204d423d857717c5142e4c08f15130911ee253850b0a5214bc68c847b19cd142e2858d750a56345a2bdc6b90d7e28fa2bccfbb1b1a28fa2bbcbaf0a5a2f9a2baca530ad215ce2e989968ae30c2c5eb456994a6293c5258a551f76153476e85fa8a1711ec678852b19c512c625f84c1127d127e0cd81d4893b213419488868933) (q (ReplayFast.packedGroup 6 0x21344b789790dba12fc35084f302c237941db83f507f225c41cc8b9d04c62f421dbc54d076e1a442da80f10ad51d4e178897a8e431d7c1f3826f07b61d4c429872108aa150425383b711e6204e19389ee8e430c9c50189eb0e4227dc1978801102627ca429c32713f11d4e3a9832711450ede2a687cb0fa21f544048ed30bea08f431583b70d12214c4c248a385b621bc501896b02be0edc18f89f3047a0a64196834d1da63da43ed8de1103a38cc4fb475385b61d4c4bd88a302be0edc18f8299069a09447b4801b120702447d3475f84de1d7a470c4550a891d7e46888e102de15341f383db065621dc36e86a10d4613cc0b0875f0bea1f7c3c788f313dd1d7e03f886f1bca0f6c315868d0d1611642da89ef018a1d7c19e8f4c92032b0c31a8ab491f71154344472193d61c844fb48f38ba23f0a478ce17140523b64b5832712dd23ae137852b10ed11ee35d847a91cf18ac34048e3895a12fc5a648c9818602c446448e1865627e243bc32910ed237e19589f091ab10cc06248d1865627f2467c32713f9232616387f490ef0cac4f6482d8b723f12395cf250e551e1e2aa85df0afd1d4e23a816309e514ae1a0852a8b1f1aa46e3447b8b721b521d9c34f075f1b3c37b43159552174c4d342f182be1e1a137c127076e049678f812483e30ebc37b4125824e07c4137812508aa151436e82f10d460c8c43b81d2824b049c0f8826f024a19d2178c19b033e0c820ecc2db069a0c72092c1f105e203041f9802f003a04941c281e7024e09bc1ed81d9065a067c0d2834d06461a8c1d9858d0ea6163c421882d065211ec4b641d983ce03041f9838504de0f6c18e832105a61a8c16d81d907660c542c688c90a9a210c416874f0d72118c6f5882691932a3c5568aaf08f628d2178c12705e21d66789832285e3049c0f8826f02a2059401782e307e60c7431d832d0cea0f6c2c684b10ea6163c421882d06520bc23a9c75314a909be160827304ea1fd413783f30d4600bc191831d034a05920f8cf1f03e10ece1fc8e9f04e907c603f812707d60f9c1d988c902c2058c24e8e670eb2233c139827503e20fe418e82a10d19233e73380331197026413a48c987ce01fc36e82c11eb21a84351827304ea13cc18e809902c20cf47f380c48eb3399c3ac80c490ef02b443b48c58bba17144ed48bf8b96174453248979282369451f4891911a2c7c267895e911b13242668948910703041ac487f8a66373436941d98336076443bc165016200bc1f948398a062d2241ac3a71e0120ae3ef878f1f811f8e07e811c801f003c47146e181860fca0d7c7b51e1504d625f887d0db1049e0d78135024d0096012887e8cc711542a0460388c6220a240c53308fe06c40868f46884f0c4c5d941279e3e08f41ed86630c06049c24087e30fba109c3f78a7114ee29ec53c85cb0dc11f8e2fd854d155e3c545554481951e2a5c54a8a990b963c5437087d50fd9109e231809b07b61f7c3f187a70f763b440a88185021a12041ca88e9084e2232370c62f1e5a19bc1ca843b11d11a06362832f0dcd049e04d83db15522a4c53a8ab9157a2aec35c85cb024e054441a4127830a0434093893a8c07198c77b809b08660fcc017801d1f4e0c6430146638482026c11e83db112e198c370868114e229b453d889114f2153441585fb14861f7c3f187db0f1e1eec40e883914de11544748689072a16d47e0483989fe1394701840702a20cb47f28a2c8d030f6c43b845511d21a242a083950b6a129c340883910063eec556875f14cd21de04d83db117e118c3aa887710d22a6c2a685fb0fc61eec7688151030a0434093893490ef2abc552854d0bf61f7c3f187a710ed1d565568ac30eaa2a8a45fc3db151e2a5c5468a990a9a12fc35c85fb0fbe227e4028f3b133d1b8604d807f08660fcc012838511d2116406286dd02b21a8c0c1819f063d198e5548a93115a29d433186e0912f14ac31d8319111b0fcc0c2802f003a048a441c6d710061e943da847f1da204340a8818490ff02f41f9439387260fca43ec80310161e9443bc7c71dfd21a623188270f6e1ed43d387c31dfd1b861ed882b0dc211542a288e90dba3a0c424c31317111b8655d8abd153e1b8425f882710920e543da810d0f863bf2415c09b00fe0b0477287f507ea116441581590189198e04d83db0866198c41b88330dc1219e14d86f8835f3c7c0d748638d7212fc76b882690c325f41948a4c905b20b44bb47478e8e206a429c5b51f750dfe0d1810302c906fe1a08602835f06bc09a83db037e0dfa423c5cb0ce1210e4c1832914a50dfe11e86dd0d460dfa414c1510a170cec7f2437f90520dfc53d8a7714f2211c538437f90a6210c4c1897b130a0dfc285484390c2210c4318f150c5e1ae43f187db0f76207476888410dcd218e55785cb1071210e5478843095a29f2430ca971586118c78a87e30f7613842828a8890a72a545608aab08c615342fd87e30f7613842828a8690532af455d8aa915722a4c4bf8a750d72172c23188530da6200c3d287b51051214e2568a8486ff1ae42e5837e9093209c23184bf1bf9211e2e58f150d720dfe1bf87de908715342e585fb0fbe1f8c40287a70f763eec3698a990d2a20a6768817108fd1d564148826837f06fc36e86030d3a0d4c379843307e6210c1c2845701261042390c4bf1b19) (ReplayFast.packedGroup 6 0xca1c7c07b071d3016190831f00fa1aa46024c13818602c4165458f8b1e2fea608c34106e5303e1a085f0981b06040c280d703b5302e20780db08b9301e1478250980b0d046f4832118070a6c37a4ad58d7a1afc56a4c0185b60d3c36788ed06112ffe28e84390de92ff618e83fb0d612fee1a086f697f30fac0194bf78c5e40925fac5530c6a3d447be494b899a13244a549078d2a0cb42fb84e3047a241a5f9c1cb06e92fc619d82db1f9d2fbe71d8e3c8b5f16bc2d58bed886e0ee25f1c0bf035a37a25eec15109cd2f4618e831f025a05640ad8fce975f04345d4c1b103012e9e16d834f063d2e9616d834f06392e767878e32972b1edc3d78dda8f9f1ebc3db41bf837e1f3a576c6b90d7e2bb25bdc6251d6d2d361288f4a954f16d42be4a238c561a2a468c8d112fd20e627f88389423376c49f49b38aa62dc24d3c17b0641245e5598a5292271b442b086b08f631ec44fd490f9406242e195898491db04b418e48df812e0e9c20848c986460c7c14c825090ef17444d94025a02e00921e6c3d507a60f346b648698a0a2d32431c6ad063905be0b789829083080c4d648379b3e1b4a416c61f0aaa177c2be48218406268231dc2db06960c720abc6d102ad15a635a85e489cb11b402a8051091d098e27f87b710361394092c8411c0500960128a7520321884092863b004a098c1ed8a7914f629c4410856913e229bc52b84c90ba221a2410c621122d207e2328a1486c7188c77240118d120044347432585b60c920f3cf6b1f8104d62598362824b00945218125004a079c0934125a032009453d8a790d72290c538854d024a049e19389f0824b00943118125024e026c13b899b03fa3e72012c13503ce009431d86c1876e27f2012c135004a18ee13181e70c750096131802508aa04d431081e70d811f4e3e98fc090230e647e187d39f521f4a012d01900491cae43b88ec804b098c09a81e7004a18ee1a086f903e210cc326890b07e5009613181350e5615340f386211f92009403f83db0c760fcc0188385102218ac32685f504a221dc3ef81f1100a0d4c06284591c0a210c4bc84bf108620b44304811826a188477b463b826a079c31088c883cf1884131802500fe244c0f3863b1ccd1cae7e483db15362ab45478aa7097e1aec1b18a80826b188409a4603845616ca09ac72b026a20443018455103d1b062a288c90d81207e4bf89fd06da0eda301c263026a204455e8a93157611541ed86b9024a1504253809b0c05204609a826307b62af45498abb10c62a7a2b4c45506da20da09acf1f102204d439582631b820f6c22a85450a82129c36080c3016210cc3fa85691306073c1634569903e15a446f46c1804a01fc1f98ecb003a035c36e8fd9013a1a8c191831f038e20822b4c6b90d1a1a242da8fbb10061b743da87dd0d821a8c34e869f1da20544191831f047a04b41b585691da616cc1938a2291bf27d44bb81cf104f0c9c523481f940626140e789188fc30e143f04811826a1154093812511d2026c1c282770fc301541d646c18aa6118c3da87dd0ff23b4446f87e08903207c2404573934e2922240c6350d821b9209acf1f0e56098c09a84810ae51e3e3fc8f068eab1b5c40187cd11e62842240c78f07b620445568a9715461d542a68463104e13fc11e87b70f763d2c40f8a3d1bf61b1419684810f9120461ed8811121e2d244fb8b7b10d22df62568a7e96f7174c4d04b4988c6153435c882709fe1edc3dc87bb0f921f6c40f82d31da63d3c701490f951a27d425f890f10d315347dd88030f9a1f742b5825b1da5204635c83db12f62a3c54d882709fe204443487bb0b6a0fe440f8f1d0d1120961018da08f1f2abc5618aa5104a1edc3c788f314d1209654c83db1b162a2a2b9c13504c60f6c49a895f1692292c412857314a52d264d3886315670c9c50049a7864e27da4afca47064e27d249aca0312330c9c52a49178582244e09281271f611206169831c826b04d413183db024a244c54b8aa308c6209c27f87b70f6a1e9c3e184b10901244e35c826307b60494093809b04ee07f448b88691536244c4d04917951e267c489c54d1f39243e2e9899e826b1cac1318985155e2a645618aa508c6026c4d685d30269242e018825091bf08f446f4909803a36aa483c151064120de03f8455106e1b742a280c301821fd4351836b1bd20c740b2802d04a1241606b809c91d704444a0483787e6007441b8fd70139228e34e869f0b511cae3958167024a05ba395c167024a228c1958a0313de0e642e884c30e55237e0a882d30645228e0b3812506563c7c4fc42638c42098a426c9f1065625ca3e7c34103e11f0611e8f4a8f630cac4be43b5865625ea137c3b50b8a12dc13747a982c20d4c27985958d4e1bda131cf1f04c509be13786d68a571f04400426f90121f642ca426384c60bc4295826f0f52197477b862b05e23f241ed897b12d625f42a685f50fbe1e3c17589628f5323ac131475f8a961aec71842638ebe098c17889728b07160c2bf83a91e111d7e137826311bd1d4e72586908e431f1c3d887a90d86118428187ce84c73c7c13144ef89de1ac2131c2630ebe0bc44c142638ebe098c178897e876f0c9c52742638ebe0f9c137872104c611542a08545094e0bc43a9807f07b621344b783b703923792131c2f10ea60f9c03f83db12d6))) (q (q (ReplayFast.packedGroup 6 0x1a8427c8e9309fa2afa380c0130d5e32da280c621082113f63178c631c2217da009cf0500262a6c27e80131e0a1404602815102be1c0460b87028e47192c68a4703897e1c0c5708c8115ad1c0e35f8a8f1db22a02380cf05002629c2280c0131e0a27e47828013064e292a27ec01305ab3c1455642a99c82111a089c4bf13ea27f4438886d13da27ac231854d0d7e3634401880b101a1f343d287f90f8e1df44798e4308fe0b5416b839707361c04381879d0e5e044c0dd83650a6614dc28084fd01a6112415487228f9f172c12b47a78c8a3f243458e950d111e5e3d98f6c8e131f44384473f9dae3db239bc2551985095e12b87ef0f9a1f747cc86fb84b6330a318c82b198511f668e86d881eb13e431586fa807f09ec07a4013802629fc01f8c1700262a8c2568ad5153e27dc20fc9a1104204a62e98d3e807f29bc009c03f025218c425f8c17180a057c0a88341187e004c5428a7d0a9a118c78383e18f6a1f743fc84e305a613e418e86f901df08f431585f6802712fc76c8a931462153423084bf0682226c44e8d8d10061e943ee87f91e8611f416982d501de0e5c1cd831d002608f43cb85f70bf6107c1f04631825200fc60b8c0502be05440b3813395122a5c45d88b7157628f4258846109f6391c2a686cb1a3231bc3e787b7072e0e6c09987a70f921ffc7a14129807e30140af815114f229b4535846509f61af42598e470f9e1edc094880518021cfa01fc03f0ae504d639b8d8c807f313401f81350c6212fc7828885174e35340a88dff0db2200c3da8c3d1c8e257a442cc3f0c6212fc19389f513d627cc6c684fb18e2200c405810d0f6a1f1c7238ba90a6518c625f86c102be2e9c61f854d064e27ac4f98d8d08c2240a09acab3007f35046268a53007e353425f89ed187e2914523813507b63a4c31086a3035e05446e4830b132e080c5d941af89f606bc63f8c6e807f305c01f43df93da293c52289971bfe1af41018d3e807f12fc4f68885149e294461f8a45148e172c23084fb026a34fc36983dd07be096c102820104be200c40488010f6a1f7438587ab09c6330c33984a30c62111401f4d41989a294c6a084bf02be2e9c5278a51187e29142a685cb08c21b4c481c8030ff20b4c4814d4d869e1b3c5d383b30dea05646a3c64b0a39350674986a31207057c6558b5118323724191831f119204b41a9801b03f2240c0fd4d3f8da634766cf8f989a37376c3d588009a331b2c0988d189a2f1b2c68b4c71897e1b5c40187a51e8611fc2318c709a3313ec3e74d1782621f3a68ac64d1bca34465f980c48f9f1f3c27141f782be11b40fb84f7106a32ea476c2db11da0da2374c6c308ca141434b86e8983300b460c44a587861292682c07f1cbd33c60a8818099cf3d5409f802d05c62322671c9ff040626a2668c84114053336175899e95a738cc6fd8ad299972a1453a89079e822ebc79e42d185a217da38bc69509c51bae27f854d0c5e1bac48386e484af1534338825704be1c5c661c54d0bed2ade3168ab6997f3e0c4644cbb87d6305265cca031e7a27ca65bc15f09ee3c0c1f38be30a450ffe1ff8182996b080c48f4cb3906a0e8460a4cb18732390a657c0dd030d32b61cc85cd08c61f4a364c5530d9218b410e859683ef32ac5a888c906460c7c00d8023005a0a640fb8353018a11b44814cab8a2e0f9c27a4ca987e6102a3e7c7cf09453296218851c98df31bc7b64c9f9e0a325a64ec8131481325e4298a4a972b119427d8b951c8d32560c081830096048a648c0b10a45321e6ed8924990b376c4964c839b2e1b5a640c6bd1db131fe1ca8e0898fb030c14d8c7898f7056421c851c98f3147437c49b58d9a1bd2155c2ad055626d263bc2ab0ce131d63178bee98e70e542044c7196020c9c50d4c6f8f6e1e9c7214c6d809e0612635c62f0d01319e09682f585ea0c723ddc3231e6e0c7a240c7bb090131963f787ed0fba364c37286eb0d263d42631c62f0d8a1b92602c341180931861ac8de898bf0c9c5144c5d887613e42984ba982a22ea23ffc2d50ffe044a3adc1e30e021d6c11f4c2183de301a3c3c61f0f0d139e2708c2109cd1cfe6c68a2c82a7054c39f870298af18bc3374c538d6615547ad4c5188c63e225bec4bf16f92bf672d86d495e32bc457e4c4f8d762ada626c9f1064e290a624c4b10992295a578c4c915e12f8e0598be2986710c4291401f80f6007c6114b3380c604b4590cc15063907ee01181fb04960312010cb21096230744a9802116712c865998b7d16412cf66198c1a96672ccc59e84b716152d4603d8029119121be4378327110d2c8659084ab16a1311655e84ff1525310e54b84b314f906be72384fb035d310619389ea98772a1449d8a39187611946ed4c2182a2308225acc3115462a2425a893e987f1afc35e8a2e987b27cc1938a4498772a4c27d8a84987330e454c84fb151530e628184ff14f930de4cb8327131d30ce05d8250986330744aa4c2f985630b63c08934985727fc1938a50981b303418f819f030130a618e8375184f0a3c06c82ca984b30942eb85d9133130964d485dd14c9308e18f832100fa3052610c4f90b1d307e03d807d0641307626684b30992251260dcc15006630660ad88c8982f2e9c0ad8c1692ab255425d84cf162525564a384b712a9305e5d38c0102b204f260ac2e105c6) (ReplayFast.packedGroup 6 0x64e07c8c9e82a73c1407c8aac822732cc24740f9822603e454f41338682301437a81590e4503e607c81330226255207cc0f90266044c4fb841f154903e607c811302a61aa4406857282a7044c0af8c050ae504ce5518113822604cc4a5896109962caa099c11301f20b6c7828abb13fa054c55e8133188a0c9c52787ff03bd04ce07c8113115a22c409982e305c21abc0af84f70ade046c5fc4153822603e44fe86a902a60c9c4068a4e82a727f40af8c05076d04ce089813302a612fc53a415381f20b6c099811300262bb41698f0502ce22bc4558abd14ea0ddc5498c4508c60c542bc880310021e943da87f91e4a364c23f8c510a9e15441cd8e0301da064c0a9437781f2044c0998013157a1abc782815f1e0613e41718c95202a077a102cde506ed044e07c81130d5e1ebc3f9854d05b60b4c61f820513ea27cc4f58c1d08ca04d2102c0f90d5e044c3d786a9101a30e416d87f3187e1a6c60e8469040a28fa34dcc3f188607de094899e822707dc3f980f905b6044c4fa89f309661ee2089c11303ee1fcc07c82db104e1d043884113802607dc3f9854d01f20b6c16981671892313449a8113187e209c1938463148a1a6c3908a4083ef03e43578cb701f21c047c686a90d4621bc0fb480f8b9a299a3f9c0f905a60b6c2a689170d5e1ebc3f9480d868230145fd8c7b0de91fce51e8a890d962a5c27d84650ff21eb450847af82be301465b456f891e0ff40c2414f8abe053a250c81910361f343d78f99094215ba3e7c15f063d107e35c841e81f312d407c473f8d7e1baa07cc0f9153e1cfc07c89f714fe1af420f476f8742123a39fc0f915451c0e2e5874717ed120609286d681f3120460e80f889fb18bc3e7433188c604920efc3151f75049640188010f6a364c09284e281f3120427e80f903be2a1435e86d7150a136c40188010f6a1eac72388291875077e0ef80f909fa12044f984fb06620f8450187bf202e27fa1f0c6bd07c10cc627e81df13e613ec26d848100261c0c269851b0f7e2f9c74989fe83bf0cc427e848103be1ae427f87bf0252405c4d444698ffe1b5a0efc0f909fa12040ef850b02a2305c3be8a8a83bf03e427e8481187e077c5178a3f07c31fcc6e341df890230fc19880f909fa1cfc102901703bd08165458941112e119468d41df890213f407c873f0a9a136c6e3834102a2056476c831d112a22644998a8718fa36942e5876f04a2200c38481e703be0f8410284688e7f136c27c84fb187224cc1a08da50df20c74401862b07bb08f43ee8cc2866303e427e84810e061ae427f812907ba0cc44ca43dd8a161cfc4cd4129840604a2198c4ff0f7e1ae4375899b10b621645a483dd06621b5a375c54d0dd50cc6401880110161f343da8d930f8e23cc6288e030a6614c40c4833101a2203a3ffc8011016364c3e38e030a660cb40d885f08fe7054476c40f9890203e42668925090203e4266832712591d062598c3c81f303e4360473f82a21cfa374c6b90fe50b6652187cd035f23cc52040f989fa12040d780f9174e20340a8877d13e503e6172854d09b630e449a86b9187a1ffc23281670dd238cc0a88819103623243fc87af03be03e425182d90e823d8a406c4db1e0a353419383de835f13f424081af0e221ee23ffc32d063e05443be47b993e627ac27d84651b1a20043d58c868e23317c35a8c3f064e291427d84651d2629442e586d310021eac64241af89fa136c240816700261c0c6268c3916921efc6158621035e044e4f68113065e27aa0d7c3db187e0c9c52281af0e2205445ce47098e1215aa27ec4fd09021ee43ce8c430ffe30e454c8a93101a2fdc80b8a94901b29f435e889f10351ffe54989f50682305c18e8a31047a363440187cd0fba330c31586f50d9a333454847b989fa120400987030ffe146c3dc8c1918722a4c4068f4b0a1604b40ac8bf10da22a4431a85b90299203654987b90d7228c44068f550e222b4c631832d152a0c740968e93178a0ba45d6480d94da29f418f832d120d1ffe240870302be0c7c191815f047a312419686b919961b5c40188010fba364c7698e0307b613e427a47b9896612fc59844fd89fa1ee23e4cf5d1226306a3dcc7b912be1b7c240815f063e0cb43e489f313e212cc79f8baf19711f260af831f065a0c9c61e890714851ee638184fd8f3a257a240c7b91832245c27e8c171e96142c096815102b22fc43688ac309fe2aec5448ab50902391a27ec7b902661f243ff815109fe2a24374832d09fa0c723ffc4ff064613f611e8abb147a153427e9017157d1f2648b87b90f92054451e8a89172a24fa3e4cdc715851ee6099879d152d12861e384a08f6f0d3c36788ec8f3b057c18f86b508da05a465b86ef197d1df62598c808e0704cc0098703157a280c25f872f108211f2397c5d313591c0e0098a7a8dd7174c41244b187b61382099c2d5154629e4009813305b61a8c16986af15862aec51e854d0d8a32dc54b84630f921edc3ef881b0dd63a4c55f4133922e29e4009870315762b0c60c854d02663d2c096850b02b205447a5823d152e31443dc87db0bee24043688bf082672b0c0b38a3d152e12c40a88132896313fc18f832d1bf620643d284b11962299a381cac3157615340af8323025a23246e48b5102be142c51e832303f208f418f833f1bba07ec1f384f707ae)) (q (ReplayFast.packedGroup 6 0x15042a385131ddd0c561c183bc85a3064c66183db047a269c20541f9901e2afa0c9c54d0be905f608986af0f3a1aa435a835106a60c5c6f0817d1f1e060c062851311f105f6714853b02fa064c37941138d5e0e3c089417d891205f42054193886634120a6c3510ade061c09980910a263da2099c56f083e077c2a2412580262d442b781df032632fc358817705a215142188392817b12442008540817702ec1cd80bd05b607e205ec0bb073604cc1f08669024a004c05e8aed14ea2a4c22a836d09f212041698abd062a118c369814d100620043da8f250ff2364c27083970a96380c146849889032bb4549846309022af21f0c0130be60b8c3d7439b817604a409280bd07362ae453a8aed0b961b4c40188331e490e6e05d82d988d2004a0fbc5050fd104ce00981cf02661a8c354873b0db904a616d8696824b04943518e93002602ec09286a30dba0b6c35482d30d5e073c05e83ff02520f840e7812708c6153438086b90f1d04a62a6834106ea1bd4151862b0cbe200c404870b108e23dc3fc81291676119459b412988c611845a54125817602f42f9839b026607e40948a030d7227c43aa89eb002611540928d8c825304cc2f9812903ee0b6435c801308aa154216cc5f3026604a40fb84630e5e1f4c1cc8a6883ef2a6435c81f683f330640098f93039e3d2c285833b025a05641ba82bd058a0944107801b004607e40fd812308a6061c1b68431087210d43108603081104a653d86b90252266a099c0131f26073c1a082d9063a0dd434e82bd026617360118250873702ec2f98013039e02f42e683e10e460e6c09a47238be61a5c1f08013039e049c3918a3f09fa28ea391c6bf0e0213f436b88030f9a23cc5324127952a049c54c43e187c227c234bcc190026073c7a5833b06ea0a3c1288c290be3006c091818687c30f8453b45cd802602ec0e78341182e17c216cc0131f26073c2b78341063a0dd415e8e9f04a20db40118df2826b287c51081278b961e043f9832d070d02ee36081270d463a4c626812705b60b4c05e82d90176153419389f513d6118c35f81348177049c35780bb00250b66626812705b60b4c35780bd00260b6405dc79d0175153e52887bf14a90b6652384630a9a294451485cb0d7e1f12093c6c10a9e049c05e8c4d05b2004c2e689f508aa24d435c85518dae04963108463100604943d284f91c86009463942d9864e02f42a789350d721b5c16c88028a9f049c2b7819316a2004c4378e930c421a742a7855084af0d3c6e841279856049c05e8257119e0c9c2e58a030f020d743f943e189fa29ea12bca4f13da13f452a41279856203412b81270d820c9c4fa839b88c61a5a12bc0bd101a290c52785cb0736004c5a882570c56291c1f088870d9a3f1c52286f509f2144c60b83511dde28a4391892c901b02f40af8193063e0cb44068c2a903f1b442d5480d903e2034467481f949e20362e58c2c8fff118c2308b008fe718bc71d8fba8fd311946ec47b991f2060a32fc6d70db21af435f85cb15b502f605e86a31d26197a3d7c1cf02be325239dc34106ea19e437a465f817a0b6c169865e87ff057c1ff84f68cbf29e455d8abf151228f42a684610d961c1c3e5865f14cd02ee16d82e30d5e004c0b3815f1e0613dc288807f07d6050c63080bb182a0c3464a8035012e14ec29e8cdd1abe33fc68484870e763d8a34bc9ff0d2e27ba3cec50f1e051d0631687e88c6308f431843dd8f9a20f21cdca09141632b450340bd87362d440098917039e17cc1ee84550c4215143618525017a030c2188439086a102420686038026115431081cf0a8a1b0c749869d1bae025c0488db3075a179c0188b4d0c051b0e0ac8be287bb2aec48b87410f3a2a2436183dd0c5e2afa3cec5f3152d1d065ac8b4716ee118434b8b2e8e47118436581311a2e128c0a887ad03021e947d645cd8c42004c0af85cd004623222e6c15f05e20c7c1918de10a1a14447af44a18b9a18bc361850508ca1b946328819094219c43ee87368e43149422785468e23119468b470188c61c0434b8a688e032cb41cc87d30baa27a234bc3990b9a1f4a1eec5050d2e1b940a8881907ba0c8a34bc6c30a0a119434b86e48d3702c429245f382be0c7c19e833f0bdf2d44009815f1192378401180c507ce14341eb456f86a6056418f455188aa11fc28980c501223f4a2a7c3510c9a1bd2265c5130df111fe77986f288d3073c607441f86a2219c18e43fb88c6207a1cdc193002630645a8839b122e073c602834117f60dd40ac831d0dea144c096828f07f60944011803103de07ec0ef847707e602441db86db08190e6e34e86cd1d262aec5008ab507362afa1f0ca4f073629321dbcbfd0de90e6e2db862d04ad0dde1a88c0306390b460ef840b02f202442a285130189077e22b844f0189064e0098b5102be143c18f88c90f520d440118de11956031207cc6af1965004e07c801302a73c1454d40139e0a03e45548f050326004c35482d30d5e054c07c87af101a22345478aaf15021ae441c86d708ca200c40087b50fba1fe46c98d8b0be617bc16840139e0a004c0c9879d02a603e44468a8f15021af41f084fb08ca1204557401381f23c141bb81530026077c5578839151e1ae45388a8108c212021bbcf0501f2004c0af831f065a2abc53889071501077e47184b31669) (ReplayFast.packedGroup 6 0x1b8666181fd047a09ca365c62305821a2a361c2a306e11b0630e8ee881d7051407544a18c2e128234dc09b1d7d124e3128f18832b06b40ca40cb8196124a0f9c61b1f6d03ae0c580ea808f011c0f942bf857e0ae406246978d9a196c37a46679f9219146e885df1d2a1a2a32fc5150a8918e60728e2e8c071bd414d8377064204240b245f38c963bc22d3c2951ee915e61a48347018915de0e883748a9f143c2a2451f902a3eea27ec07900fe103a262c07b00fe13da00fc07b00fa02cc05a8e9d003d12f62d386b08973073c0c3439b982a0e6c01944af8066056c61144a58c86120434644a38c86183a250c63d0c1d126603d807d06450e1603f8384890f06b418f44858856148a0bccdb70b5905760ae817889030a3c14a860e88d301542be441f817e384a205c03b090d101619d830e870b0e1401944018c721de43bb40eb81d604da1ffc2c104f10f96285830e87c302b434d43df853a08b21c9c0d907250ede6a78d630dc6359a1cdc11902b63032083c1070d610e4e1c9868c86bb0f2c64542dd85ba0d721c9c0af0162199a1aec2df00650bbe14f822c85b30b644a184cd16150b6626384bf128d0b4635c8c82822b1ae408a42cd88e200cc08c848c855b17144cc412989f204a2128c09b0819086e10d8af715fe12f4581421b95e2130c25f8af28247014c091421185be0c020fdc21d05dd07de5738ae50b8626c20e3c0fd030505f64ec821d16d905e623a84f2829b1b5471e8c4e82531d1c81240f9867a3a5a05ec00f094e004c07c81cf017a151c22a8129001e03e400984a7039e150c3618547089e0b64292815f0be6060c3518e7e82971414381413589fa049a05dc35d1b31008e05d8023098a12bc58b4133881a3b2c1f28db4824f29a4267894081f3245c07c800e824b133c52b41138986133c4a740f981f22964267893281f312dc25d892e81ef03dc26184ad141d03de50a84b7141902ee59c895309722c3a011c94d09562572007c01301761ad400786dd039e3a4c07c80231e96142c19d8c1702b20dd414782cb016214947eb4023802602ec00781cf0d6a1b7407c80f71d26004c45f8c3f05b21b4c40087ab004630fc51c8a93157a24ec0fb8a848047073c0898135140627fc01189f2822722fc61f86d310161ce440087ab039e049c08984fd150e24f40fb8a3a82272a2c51f894108ca04c425184f911f20b340a540f988da0ffa07bc0bb001e1ad474980f7157628045448abf14ce0b6c60b85f31586128454b40bd80261ad436e81cf0a8e150c20084050d86122c0c186af08da02f41a0839a81ef1ad47498a67157622e4544893f147a1534365813101ee0b4c354814d152e11943fc87ad094607dc27c8bfb158503de55f8a011576004c2f98a9708d21284561400f801e0b8405d86af01ee123408d821505b60c342458d2502261ca407c411380fa01e44398d4504ba337207bc0bb0d6a3a4c09980bb001e245c45f82db0af220046c988030e52339c16981130912053407b8c3f0a9a1fe4092817908ca2a1c5458c6b145d05e654a8a9918d628c20a6c6af106a057c24c41338176003c48b80130d5e1e7416d8ce70d521ca461f88bf02fa044c36986f70dea122440185390c561f7416880f782662a4a007c0bb0d6a3a4c00740238a0a1efa007c00f122e02ec0bc80230d8230ac2e5878d10061f347e08395029a122a011c0f7004505e60078917117e0c342f58d6480472d44009856f07360d441c9400f801e02ec48b80230d8222fc60b878d10061f347e08395091e05363538bd1065a30ba092ca470a9e29142828a5480471b0448b80bb001e049445f8c3f0da6200c3e68fc1072a123c23780230d6a0f840ac814d012e09440c3831d1c520d64370840a829b1ad41f0815908de1aac3538013117e30fc36988030f9a3f041ca8f9903fa15343ee872900462d44238814d063a2ccc11e824b0bf6330c0ef83db0c56102c0bc88f91c0e13e42d9854f064e23c20a6c55106b20a7406181fa824b02ec0078013122e22fc61f86d310061f347e08395091e1a9c3ee8729061a2d44092814d039a17ac0358c92824b0c7437a823d0c56330a007c9170176049460b8023090a046c35a88bf0f1a20046c981c7001e2ae45498a85157a1204282883b1561071e48b80bb117e049460b848502361ad43948481015617841898d6b0aee2adc5604125824a1b02099c30d157228e45428a631276293c4fe8c3f0da6119409882ad100233f410d87ab0949049605d81250026071c108830d0e5204ca108c6b507c104ce48b80bb0046004c5a886b502b2107c36e8457089e0fdc0ef88bf02660c7473485eb07be344c6a583611aa104ce14c82a10bd60842092c01301761ad42428489122e1ca4092851f187e22fc2a6830d02362d4436988030fba0edc0bb817b02661bbc29c831d0816173611e85cc876f004c6f08dab192504961db8351024905a60af84f6817b1c8405e40238026057c0b4831f11920c8c6f086c30a1a008c7af41c7838e05dc3dd4251803600741d3809704a2061c0618e29195117361ed85fa8aa302bc056835889331abc7c68cbb09ed12065a887c8883f12240bb817b0a8a386c20543e180261eec5f181c70f710e6e0098b510ade0c741cd824b05361bd4353848b106a0e8459e439b8b9a0e4a05ec0bd02ee150a1c9c1df071f))))) (q (q (q (ReplayFast.packedGroup 6 0xe4436c4a6b854610ec3394a639b36004a4a2c6af0d4e2fec2758dc6919718a418d88cb18291b5e32282f68a6738fc23344c18376130429941b383661f9a312cabb150a1af431286b50d6629d455484ad0dae200c3d2878914c5189636e89450c4a18a405e8aa893fb38ec36a497f88c637dc271810d19e125164bf832b0dba18a44fe49438c523ada443c42d12a9184e6d184f088bb10b422e451f831e063428f43dd8c5e0f747e0429b8c26183414d86648227221c25b8112910f221c25d84c71611221e4a184ad12891f0e44386908d93170c36441758f6a1f0c0ba853294a707f43af47858682169e2d38bfa8b0318642c0439d80760e743c280848a9315243498fa50c1d29464b086ab0f71293e10782130c46393a51fce811cc116be01885ae8a4b060c37881ad0872057c29246798cf21b723d6c59d0f59196636685130cb21bca2d3c37306e2169c37a4a31871a0ee22c1c02d0062160c1d6404f809e3a12510c62f1985287e31f82f6942b1b3437b441d883a3d9a508c051009a0612507c0fd02c9271e4e385d3164d283630d902294171a746cd4a098aca2582503c5cb1b31032601d80c902d63d940aa49e98c3a092413b499f951e267c4fa82eb1521279e31f86f48207142c7a5833b02063e1418449e38c7a1cea4edc62305821a424ecc6431d1126fe314827890df04b443748d5805e007408e429f94ee04444c0406380fe018c14f88d4886301fc2188f7292a7254c66d8cd504aa33624dbc1a7194926c61608370934f331466486e319350c0e21183028b8318b42e0866e82f308ac0bc499b872a0f6c34d49699e0605a42438c3292cb1874124861292c30fbc755495d8c3618a400942518c5209424aac2a11ef1254e4a98d4304ba348a4a9c26104b234824a8c0d11d5d253e05586650866184a4a6c079012e12ba4a5c3e9128f186c76242b584f6095415a45818aae1602097c383025d168607385a08b471bc41f044bd8b4612f2491c6f30d4a1832226c18f0899248614a85f3018a0b3c21c8fbe8b430a54717445d8cfe1172116c5a104590dee209837b07c5041e0828106889b105c226491b80be037c06244c9831a09fc38f42d985b22df426784c912a123ae6c68aea8b33152c2cc48bd924a25ac08889f08fa710a400e87d2916b144c75a485d89b22f5a424c9bb097e26fa224ce4108911fa616087e9109120a61858bd88fd30b0c03543899cda2e5a11cc04f071108de19181a5063906e64758984836b06d40dc41b783fa01920dac1b5037606dc4b241b5936e06d44b441b9924624840dc891a846b20a411a8237189608d64148239046a316211bc237188d18561e88d7e83b7188c7cf40a780fe01f47304027917a18540ed8f8f03b622f403c8027002e01ec7cd8621105e214408e88a1099a029c3f488a7116a13623f4c8bd0ba62172053c0a70fd122d61d284fc83b722f40ed8615916a176442e41db816602a47cd81db03aa3a8c03e8499183e004c1a086ad0942185249dc07900fa3a62489c61d1d190c9603e807b069e0c92483c07d00f63a6a30ac0b7016a01fc03e8614907b1b342ae883c8b0718942c149038c4a15f241bc8371f8124062e8882091f31044206839507b63cb247bc03302c6308a478c3e70a1a13c2476c62905720afc0ef83e708190a0e31383ab0505238e3598f2e919f0c6c35848b987d2183245bc6b30bd522c635a84d4915f268454d820313ed22b634385ea9157057c285489f86c6004a44dc931098624ba44cc2bf1a21225e0e78542912b09247a5488d812609e2251c69f0db6128a37fcb1f0dfe2c321c4c6b30d6a0e22443c5a70d112216324863890e71924345486f8da20c22433cd3b1a020ba46a8485b8aa618b42df8afc8b1f06840cd858e90b30c6c2018bfc90af023c13c484185461b8241fc34106e1050e17d8142907b193c2d4483b8c9e0bda41ac6270afd199e1d2848a8c3f19142ef861f0cce1a222d3c4390b4d20ce1f783d6905710e42188ec4890f069c24347418b821d02414cc3518a9209e29681c0904b1ae40f3482191e6130c41b48158c5e17da277c4ef064510fe35f8f94821318741248321063a1ab4084843f0c2512862ae84a0820303f408084f2901f1154204480d8c7a3b123d9c07d053618e238bc0ab0cc210e437b46e589fe364c3d987170dc915e62bc86f68fd3333c670816b19c916de3f987e913be279c2db89e48feb080c55647018e0219ca3f9c7f30fea27742df89da8ffb28d410189ea8feb16e42e589e28fe7171c2e985d916dd1fa63f48b730b862dc23f4c5bd0b9e2dd23edc74b0f42111a0d5c1ab02810ace0f1825505651e163c2871c852f03446df422b83ea0a5c115413f828204fc0568ea88fa7039c6d547c987923a2a3bbc6190eed16662dc85988f7f188c13947b987de13da3d7c50f09e51eb614f82308f571aec3fe46c39b322fbc19686c28ebb1fd4320860c847f0c841ba819b0c7107ae0f5875d047d1b862a687d10fb61b842b5479d907e17d202ac055070916462c885891ab11e3e126824100251e360cd807b01ca38623c0c0d31cd509c603e807904e2215a294c60b0a511dde2ab860e8eab18fc34547478c7e183a39dc55d0d811ce635486a702be3b6c781472f865a1ba2391c621037d1c8625f8e38866313fc198470198d21b52377c2db1dcd) (q (ReplayFast.packedGroup 6 0x1f5e3ee87d6895312a452b4111822224ba57ec15f174d25765788a5e90fb26fc360453389f614ca254c6fd14b22bcc43e802114ce11844ae86bd14ca172c3698a41102612a452e487d80422bd458a8b1f12ba2c9423083271426026c43e846695e72bcc37e4afb8a1e3c3257bc32912e12bce3948a5f15e21a8c34e84990ade0ddc0ef84d5071f1ca41c74af19b361fdc05e4acf9b6e16ca3d1c61b07de302c6e9479783762522254c09b10f90616394870f0c7e188434e869f0fd2279c37987470eba1a340d682991cb905d604d869b030a0f6c5ee409d813a00746da416d89f605d46fb84a90f4605b43cb417582e205d47b64aa78c52026c13b48418e1621043384a7f959a172c56742c7858e03640c147558bce1d524e1c5d30b72270a491c7290c2e18fc34487550e1e248c3068e950d4a279a4b0c7290f72058c78683ef0c2e0c6451f86111d221164046c08d0819218e124886312c9201e40383190f71148e21c8522900f186c1f789610c22157440349f99e1a1aac4f2c3ef12c20c6427a46078a1e1aac35284f10c0e25ea4efc63f0c2e3bd44bd49c58d6226fe3948e8089170e9c245420b8e52143c7cb820b12f5260e327873a92f7143c379485b936e1832428c3510cae1bd23aac6170ea91c8e5fd869d0d4e13c439186dc8a87143c2a1481f8c9e3f1a40ec3a109151a660718698844f089c40f4107820e04f23a0c5530e81206e27c88968fe3406410747c59e66004a380c2a30e011eae3598eec81e703cc3d5476d8b7e1db23d5c4db02a91e163138eb68edb1aec31689fc8d8b12cc2994615813626fa2e7c4890245170e23087c480a7014c63645bd8c3a3c4c78b43b5876a27e2085c46d021516061a08c1f0f09156e2ad858116e2175459445818b9216f4592455b938a277c2dd89e489df3e141b441ed8ab607b42bf449f869e279a24ec9f7097e27c223ac07b093d119661c8a7f15190ff60108be887f3337c0b98d12878f0f1c30a42e19af636141e18d86810f104c2238e41010d09562328afa84271ac423a8473006506862a381a10a81082e37b8543101e1502077c34f174a03bc37a41fb8daa200c3ee89fd04aa17da045c6bb10b50196032808b0aba170c3b2863f0f55022e032872b04921b043a3864f07f10196395896f04921d3c032896d065e1b1410986c10c561b9c40d876d011608dc169820b13c625f40fd896284171cac124808b046e0b8417182130d82173c4b2861d093a1d944a7858112f60ff42778055154d022e4b7872b04261b042e7874f00ca25b4362832f0c561b9c40d876d0fda25941248851093a0d64062831d06420b4c35182e305c205941f888f712c6022c4f48aeb03f6082c33c886112f616043b245cf8ca6190c1fcc5c30ec9084e032872b04921874356855d063a08dc2e183590eca0a8415d861115d60fe434640658e56092430e8851093a0b6c0ec831d0696084c03289e901b203143f6855d0b861d944ec85cf0c211fb64b284330d81084e395824905b60c74196874f04261b0431588430d721b9c40d88050fda1d947ca89628fdb1cac4f1897d1372258a109c72b0492076430e8851093a15942ab855d0b861d943f686110c82399c575804d04251fb62ae86070f5725f442185c30eca1cac124861d10a2127430887770d8225ec356823714a6173e03283e91ccd170e4be872b04921874428849d0cd2170c3f686ad0aae0c7411b897b1086173c31586330c221d3c1a887ab03fa01944f480d907d203120dbc2a3036d170e2e189628fdb1cac4b286c10c5625f43b284ef12f6173e2e786710fe2201423d88428b9f1cac151806503fa1d7c421458192de1cac39d864f0e9e18ac2c082db12da1a0440e870b0fda173c4b147ed92de260c33845818e561cec327874f0c56092418e832d140e210a277c72b12de09243b286b30aae2ae43158963055e19c43f685811b26193c3a7868112da0b6c0ec86d11e2e314c277810a8b0325bc3b2872b12c60abc55c862b12fa210c35d89fc87fb27a41fe858095db116c346419195da06240c88cf695db340c67a4aeb849239da1d8c07d076129fe552850514fd21a64348b6895cb374c62e8f0c95b70d0418e4ad59b1a36543404ad39ca20c22561c0251df52b061ba872a8b2335ac2c88d3a957b143c7e3429f853e24f255dc4550d22103406c8056957309243bb4ab78d521ab42d54057881a015c2044ab38d9e143c37b4ab187de251a554c3550d2d2a7e2f4821e952712fc6fb4a638c9e3b12156c2ad14c217744d249b98d76171c36a42ad8b8e0ab20dcc1b914f5260e157896290ef21dc2e985dd15e921de43b89b8910f24fc4c1811114f107e645f81f88277041409d480f81ca221a16fc7f714c5040e16f81028b331aec2cc478188321e023aec6170eb902f62b380bc801f159c00747a78f4e374220dc41b20391176073845c84d309a4613480d8c42203a3dfc2c10f7d14a621985288e8f185c3a3401f8056007a1ffc62307fd1ea630c8ea68c07185c406405f86a2180a023c05f008d09be35e826e8f4f3fc43d3401f802e007a252c6170949008e08980228a3314643d448c58ba22312545cb11163a140c58c4a859b6e3ab420649b789da26da53ec4ed1b69053e08d8119029d29d614e82308a6f14dc27c843b004a0942536c53109c210ec1ed84088723) (ReplayFast.packedGroup 6 0xb6c19d87cf076a0c062e885d30e01057616d833b0026057217ec0ad1921076680b8dfe836b0b6c19d815d8a163d2c1bf886e82af1ad423686b0829f185c31e8688822b0d2c1a680c481731b6c34840238c422aea008c2db1bfe008c322845b0c56004405c84f918620452011c2db0022008c36880b909ae1ad401385b5062630c40da814f164616a20a7c6ab029e123205ccdff1f92004401186b5004e0c4c26b8c31017206d417e815d08da3cd4245815681730c4c027c4d71862358a008c8490626004416d8dff0c8a116c253862b05a20cb4368830280230b6c6ff85b51092004429c86d1009e1a2431180230d6a3ccc09684f9094e2e9418e872f08b500462da8dff0da2013c114801105b602e2008c0b108a6004205ccdff00461ad42da86d1009e08a42f28a310b52157409681d901710bf622d84ff0bba174441c89d48047075c011862b1bfe191422d82d1065a1b4418982f985b60c0a0ebc96703ae174c58a84ad1619075e4de84ad1375013e2d68ab70b561a7c2af8a310852030c0588010804737fc01385b50626008c26a86210f861e9c0da845b009e13e428d83390dd1013e2da8dff0626008c26a8bd70f8606d40eb80270c421e9c22d86d1076e0be417e8cff06020e3402743018626358c6aa849b1225013e6db84290812013c20641d78da216b455b8db7071a28c4214830101621a3c1288e6e836b075c6878877036a174c2ee8797163d116e4e385dd0ba2278205cc0270b6a031422d868f0172151247dc62111f521263e18dfe8dff259c37f85d31091259e2ee85d1098627223e1c0270b6a188422a86630f862a2a489ca590ba22a0240dcfbf08720bda181c303063d204e16d8423063d1f8616d8ba7069e108e21183088f4710e444c45038a0612cc08a41b788aa185412887e111d102ee6ff81b714be281405d8a650f462ccc009800f094e14d23d1c103140a2ce40db8a5f017620f4599880b0f8e200c4098a5d0f6a0b6430d8a571e4a0e543d18a5b08c629b2409c4d50a691c064c8832b12cd14d60e786b91036151c196843b0e0238da0dbca65140a297c0818b39101206dc3148ae50c4906de52f8103140a2ce4404870b017606dc53082491eb2187439d89130c5619443298e8f108e03e41f682a3063a232c19041b790121c2c40187cd0c6610840db884683f3135c6b240bb94be281405d81f91482299471e88011b261a04315832f0d7e14d479c881314c21cec3124a05820629a205dcac714fe2b340818ad10d722b141938a05159202ec4fe4ac98c5618cc3178ac90e762b2a545c4550a8d13fe54584ff0a0a2c4a59dc09b03052b9631788408f47374c57287a30d5610b45064a6d89fe29b240dc81b11b52ce636a8e3d0d7e2b4259ac6510ca60312217c6511fba10bc7624acf959e3b12597c2db034e0c7a42cc3410d9e3efc42c82f690b718fc30b89e71cea1aa4352885b063d2cb61628df490b321647a54a1394260cac4c647c58ad21f12591c43514611f1635a87c48a6712cc2994ac38b8e2c8a4f7c9df0a1e2b0a4aec63f0d11040e4ae89ef1286040a592c7170de925764ae897095a71f2c3ea8cc294d71b342c0483d8c363ada0cec64f022e0ee441e4141833a05024dbc0b10182074a4aec1030d6a2572077c6cf01dd252628a86610df1227e28a86f6907f24bc25d8a588e732c944a484bb1629132e53588e8866f1ad457841118a2a1d742bb85f28207295c19b811106823744265858f02063042265c3370222132c39c83411ba2307c081883f182236f4254410386820c3c36782db1e963efc0818f8515a51d761628b3489970cdc08884cb0682374439c875d061d132e1a08c1f107e304416282bd039217cc26580c48ebb1c8c367850b1f7e040c28a81648e730d046e88b2d0e720b0400985e713ce248c73a86a9136e371a39cc341183e0dd45f9875d038a1ce42f986f48ebb0d0460f837517e607142f98b2f18f21be4352842b0eba227a596c341183e073c1ba82bd16592cd625485f309952cbe1a08bff17f506fe4a281bf09e104460118a5f165e17ac6ff8110966725c44f7c32b13dd044626a812112e204446794b31880605941718bfc965f2bc42f58dff09aa2fa2596c4d51657225c1c785150ae11c8e2878722866f0cdc520472980261caa1d8c729076111d6394847484271ca410945818e5216020a7c729029d203e394880e8b4f1ca42d347c38e521f0a465c729119528fe3948a3e88631ca421845838e52160a594c7291fa12c863948de693b31ca44ec494d8e52253202ac72900a9168639485a092431ca449049558e522552476c72911d92266394889891ef1ca447b45598e5215622bcc7290af1187e394861e910b1ca444247b38e521eca58ec72916410afe39482be8c731ca431c478d8e521e322f9c7290be508fe394823e895f1ca4257439b8e520e6a1c2c729070903e639480f8859b1ca4166447f8e5211fa0efc72903bd0b7639482dc840b1ca41024b198e5230520abc72902ad2c5e3948f7496231ca47af4b0f8e523da2149c72905252c2e3948e6696131ca47674b038e523bba580c7291de52bfe3948ed495ef1ca47384af38e523a422b8c7291ce512a63948de4818b1ca406240338e5200ca238c72908e10cde57984a909a2008457b82df0d4615bc2b886cf069e0ecc19b8d470de9))) (q (ReplayFast.packedGroup 6 0x220a055c0ab137e18242ff80b50cc90b8617083cd0f8635dc1e48d7085c30b841e38d73079635ba3e1c3cf078a36023d6ce4516bd17d60c989b30be919962b186ff1b7219923c2c3ed1d550f561ea83d28d1317ac6ff86888e83118c40846998bc20d72344c4d90d110f5634c83ac87a71e143a083d307aa32823c2c741194e0f3c66041e988123cc40f4475b805e0eb23a0cca3197a0f4466345d59326175451241798c7a180c0bc84a086970d2c804458984561eb43bb45878b0e16242c58d5a8b0f34c42c38d3c8c1f253c30746ff8c1e184403f89be86973a8c1a546998706070a2cfc59f1461075605780bf03a919d61338c208cc7323464983d119110d761ae8c928c731e947c845ad852a19820d0c66308aa20340d08e1a896f133c25b895682eb0d3c559410d9bee390c0868174827f0e5409f455989862992260c93b1616215c06242879dc2064c76982870eb509563ff8254874b0e94790413f83fa132a092c625027e0494495413f827e04942678a2a824b13040928537835e24b2260c13f099e20fa092c4c1024a1562260c13f099e1bf4092c13f024a226c35f86b509823cbc49b44c183ae1b5440187dd0a9a079c2d68da0824b04fc26084c7024913063c2813f0d6a133c2f280ba827f1894260813f188228a2260c4c10a6e04fc3b7453791c604fc0eb8a350db2200c3ee87cd0a9a1bfc38444c1827e28a20d7c327124906ae30a8699154d04fe78285370ab2075c29b81af0cea1afc369813f10121c2c3ec831109820abc36483290ce225f431c89750c563f1c09881ab0bd6340209fc311027e291233ac537035e1d9209fc1310bd6340409f8c928ab31e5c4964537835e0c440eb85eb192601ac0218069195d13061948962835f40640d74119823604642ac42df8d660b7a0ddc21d149906de26c8d64835f19d433b8675035e1f0c429893714e206ec54d8503036d06ee0eb86bf0da6202c3e381bb0a6e130233ac1af03ae1d0480b86bf0da6200c3e683290cea23cc4b847c38ad21a6a3cbc32912391d0635f81d70da61d0440141af83ae1afc36988030f9a292c3cb81af14851e5e0eb86bf0da6200c3e6856914963e64101c997040627b2265c4cb0c291dbe194896c8ea71b3451b47418fba075c69f854d106e07f41ca85cd001d1bfe7e085ad83fa0e542e645619f2e16b22adc62116590d361a68b2e813b02742ad44c98052132217dc0d10dfd0a160688284844f1584113413b85f604ea2c1c46f0edd08fe60f823e80bf02fc02f44c98036160a067c0cf09911cbe0c789508e03307c47b46ff882a1f22142c18f104d07ae14281ea8de3307c58e46c78d8e1d0234dc00f192d173655385cd0d3518e64b789810c722612374cd531ab20f0c6b0469590421a5440846e7899e12dc4ad468980423592342ce3d15ca2022324c35306a22c3a12ac25515f1191e1a08b24838f073c0e384b882eb0e540ba46398c5e2b522d6c50f0cb23f1c32d8b288b531b3410545778682285224ec49d065625cc25f89788abf28cc25f8a2c8a23172c3b245038fd23a4a0aec83902b913fe0b0842309ea1abc243442382c213da088c6f102210ab635d82ac871b0724211405180a200ca19ec32b12c50ab635e86bf15b1075e15681d7067a0e3435a80110bca3cbc05d445b861e160219ec38d0022075c19e80bb0b6a116a19ed019071a327427f81d70d6a009c36e8503094e144419e86851bd914461c68b328a070e34281800f14bd140e1c68301142513fe1c68013166512ce1878f10871b0e342eb85d10bba075c2da845b13b9122e3668341180a1c8c5fd86f5034e2cc222dc55509150d761ae8c8c871b405c0eb42f18d721b9a0ebc1d718490b464ff832b1301075e80c8dff0a2237fc0eb80110966188c22d84ff164e2c5456382d115ea0cbc37484f90a0a2c6c19482f113190b4631180270b6a1b2c4ed838d0c56192416885031dd62c7c0e4863889ff116c2ee89a288b7116c25984ff002217442e989af0c4616d443b8ad50c5617943f4868a89ff12cc1c68011061d12ce2af84b314bd0cf600984ff112e37b419e833f15fd157e2e885d3001e1c02288c0270b6a18843d344ff9c6e004a266c1cf002512ce2ee85d1134503ee07d8e50891b0afc2bb404d809a01440c3435586aa19343ca448b874a240a217c9fb0656004c4be4429817e02b4165401180223092211c5110a890ede0d6852084531b4432482290b550b46196836714460b421d5c3ab0ab10e3680480270b6a0d2e36589db101e26c21a1c45908a20312008d01900210ce63678ba5025a1f82181c6cf06ae227a0ecc62b0f29060626684b312b10046008809c82bb21a45ad409d918a270c4628ac3138100466ff80110b6a027422a8f4b0a160cec16d86d113b6053c0968422813b027400886d11bfe16d419d850b03b206040ae812100260564181415d804e16d43658eeb02ba22120c0c9db029e004c090415d86863bac0e28120813b37fc00886d703b2188404e845508a2116422d86ff09b201ac0ae80bf06860b6c285848708ea0dd433f89a682bb009c2da84a910e6031204ecdff0c42004401385b513b6053c3a986910d120b1432380c502ba07242a281a70a2204cc0c08621013a2aea181c0270b6a185c217863d09521a2a0aec5b51bfe00440a789db02ba16d46ff801113b6) (q (ReplayFast.packedGroup 6 0xf601e86291d6e010201ec061008200f42f681e3121e30140a88c3f0daa079c40183950f6a208439c85451c8e1f22030c0410d6a366c03080410d6a00f42f6901709161c8c60282ad017e283c085856503cd01860f1890e8083010431481bf0682018401e810f0d7e05c436a816d101229dc420862d0c5626d453941718d7e10ac0fe8f990fa2202416c86d282db18a41a0854d0daa368440481fd07fe05b4315871682db1b5440187dd1012153442085f7047a2b6c16985c3150d043e31483410a9a157c36c88090e1207f41ff8a3b108218ac31687530de90106426803d00c206243e786bf037e0d042a685ed06b6368436a81e70082200c40486ff093a0e5c3e687a50fba1f64385810f05a210bc0b8866f0ce217dc3d88445045e0aca087c32b10e221b41a08dd1131e1ec43c281ff043a3d0c0b68599021e0bcc1434189807a25b44b5873f12c5018601e81e3187e018453d8341040229dc36a8809109a18a45058fa1108101860f1803d187e01840c481bf06821c8c60f81fb14162fec02f85150a26192a100c341183e3a4c34e8bfb02221bd20fdc32b0f921c3449241bf83c6243c31486dd024206e426341898a9a26144b983410e4625dc4ba84ad0b861b4c169880315b6371c48e87dd047a05442fb8fab0e21018661f896d145a28bc25686d3100618e4495403d807a18a475b806082e30d042bb86cd09f21bd4390862b03620e1c33840db8c523e8c36e86a30d3e2072030c03d0c4a01841a0810880c3078c4c2857b14f6230c4318a990e1a250201ec03d107a234201ec0610312078c312803d12d6280c4f889f7097e1b641c88803072a1e9406d89f5152605c442b403d80c212740f1818900c21894487861b0db2200c40487cd0f4a1ed4385832b0e720b44426884f12da212c79286bf072a036c4bb84631526139c1ed8a630f62152c3af82eb0ff2080412f82d70ce600f43c9837a81b70d0460f8519037e374c0f987f70a2e036c351869d06ee0312030c1e30c4a3e8c48787f70d3a1a8c30d83411b8e2b6c1bb8bfb0dea069c24b860b03be0744304840900c20dd20c4c1e3031218943e1890e83133e6c0f18625187e07ec0c48a99022629ec36988030f4a06e46fb41899d261a847cd845510de0e3447881890f762c820fdc45503f60d240e4836b0eb907ee47084550c7e0d2432f85130ab60af406241e383c6250c71e880303f6078c31486dd10122b943e68f9903fa0ffc14f44c7861e2e8a1ffc6291d460b043df83ff0dc20904049862b06c61b2c228881701f21a8c7758475063d07ee263862483c721a471e88011b26202438588030fba1f3435c81fb10e615347cc82d10c5e1c0c63a8f39102a19bc069819903c6105c436803e90e7131c46841fb898e21a471e88030f9a1ae4312854d1f321bac4d486b90c5e07ea437c455071a3e6c310855b0d1a015c1f384a890d3159c80b886890c70fbc4b288630d560622263c61b1d6e3e8c3fb869f0d46131c40ec2491dce1fb47ac80f8853f0c3c090829f174504a65068f0d0c5604a23ddc1c90f75019619480648ccb185c250822b0cc91e164ce89f305d62a0a2a2c9f3065625d2286c6dd071a1514351850d161d14f629e83748ac7158c3c2446f88de2072246c0a909191136068844c90b3216428548079f262caa0c4c961100e27e203dc07b119503260c480c890d3131c1da477787622e9205ac01701691c5e77a86f488070c3c10242bf90363efc17b86cf068a22544838f4b05b6142c1a6824108060afc3bb871704f21b6c25e88128c9712340624109849204240f8442b8f7e0ffc1a082411dd6163c584864b08560d8a42bc9f713e61df44fa485389521a322e1c4ad0b85101671b84051c4909ae75b833b04d63d2a263ce3d1006131c4268fb9166521261878370853b0c3c34440b78f6a1e943e688db016e25fc4cf423184620a741b84839865622f241bc2a106e9209e25480f906e1127e03d807f09e90be61a782f888ff1b3c24f438f88fe2bfc1c74087819a021a410c4d71e6913be367834f09de2e9208cc6ab0232123a29dc3451f7e14ec1ba480f85ee3efc1a6892085ff0f842a242118422394417f47ff8d4a1b342f488348737093c1cd46c3861e1b0a3e7c32b13d51f264fa832b12ed1f0e1a0885a8f7707444ec477786820dd46de858f1611131e3aa84c7109915662ac8a76885f1894315862d0dea1b342174755924a0cac48e473992f21bfe19589f68d93145406242f59f0a0bd2240c4811c911a666038367063908d62da821f03ad02de5a28b4313960bac50c40b5816601f405480b5016e3f2c6d582348d2f2bb40624235804e01e411a427196161d5211ac953046a09c2216c64f0eed10ae216842b0df109ae1358e368ccb18fc366855d159d19565698f9885e70df4179841a8a57195c32a80c48983188c26043498c2e334a1a3c3470d2d08be21f852b0d9107b630c822f0b1207b2060cc13123502fe05f80c106922522304c1df0819181e34c81028bff10cc37944fd86861022015c02b075a13f2262c4c5014d0fc601983f1147d10e625b8738853710e414d44c58d5613122b2c395091d11ce287860715f627942ca41a99eaa1eec0d4831e87ef0c7411b835883d3186c0f443cd8dba14e41fb84f0815715944df80ab00fa1bfa1e5c15f08e60fc427b43c78186) (ReplayFast.packedGroup 6 0x48c44a85e3041e03045df87f68183048c2f187f7030e00447a5824f05b6048c143824d09322254285833b05ca1a745ed8bc705ae0c2414481110ee21d441108b9701822f4a088c01106762f6c34f86a10c363d2c126850b06b60b9419983350332063436f812917d62ec41bf8111039610c20c3c123112a1fdc35985b70bc6083c5df8133830e26aa091cf4b049a0b6c24c88950a160cec09187f70db63b1416b8651166a04cc1748374826709a4073840c82473d2c12682db09322254285833b02460b5c09980c4830f1fd450041239e9620ec30282eb049a225405880ad1e9614a416d84990a160cec36e86b50d66048c0b281b90a4207440ef829d06ea09a4208412382b62fcc0e5826901ce061c091841083731acc10786b5015a283c17a8bc1177a2ed45d086e303710bd635986b501e20bcc41c874285e7334455742eb87de0bac35087f685d7142c0b086d105b615747a5824d09320cec27886b10db63b1441582e906ea09a42b8840c85d31b6c3d982dd9612103216bc42910450b4e16d82f510250b3e11e8f48859b075c63a42c78cb20c0c55480c4844309f411982208407080c525414599d2051467c42b9801e049214fcb6115c608744e9415d853e05745aa42b383ae1b52156c59b1ee10a7e0ae87ac8187030c731429d80321d6a14dc3bf077a02c4484429980223662143cf8507be0c72141c6ab050611c208cc3ab023109c61a1850084af0e8c1d482dc848f0e1420642438d06178a11bc25709dd08be1ee899b0f3908ae65a8924840323542c1411b903614747df40538236014c24741fb8b7607ea0ffc46f059a0e9c08d849083f71184255881083c736dc542840e81b71b3c06d41c785b60d3c77341bf81ce031422982ca836f1b3c17c41ad8662257a0d5c0431b56012420841a981c210420c4c357068505b631f834913ce1bcc0d6834281b70d3c1b44091801e049401380db0122026c2818aea8123036c00781250ace02442da817901390246013800f012220a45784091804e003c06d809108aa1f1418882d908aa205c80b885c8123036c0078125012216d42dc85d3029e2692048c0db001e049430d80270ace02447cd830b041e1b74351869f084e12940b681a907ee2eac1158bc303122f5417487fd132906261e38359090e2ca20b6c61b0dba1a7c25286a31dea3adc7cd856f09aa0e3a048c00f004e049406d81ab0c36159c18580910bce128431e878f022e062416c88df02d9062631e81170942093c0d5801f0c36062401e894d09b214047f08c8e831318f42a88f610d1902462b3820f001e0c2c013812501b606ac00f80911a4e22bc0df803d022606da01ec61b11be062401e41bf9ac20f1c2a883b71ec235a4347852d12aa344a0d5c61b06923a4c77a885b0d3e3acc3a3885106320b1a0c4c61b07420fb4204416d803e2c641cd83f681b7036c0b64171812e1da20b6c113001e009c2b3816d117e0c4409280bb0bd605c47158c9282e3186c46f8dc506ba198c6db83a1062a2fb44a3416d801e0c4426a85670bd622fc6b24133966a252a088c29b0c1900ce1f680328133026c30d81ab154e18547a381830486091c41880fd059e103464c84108123026435580908217186c6d1809880830e541c8400f804e003c0eb8111039e01040854111801e075c08590171e660c3c26c802117ad043e30d8ef50b01042e45f800f801e036e35a8af1004d02fe21885fe816f18a47c58ef51b361a8c053c3410ade0ddc5fd87a30de901ee21a84370df1018626c83d4801f009c03d8061001e0dac7d886151b360c640f78a111d8d003e03d800f0ace0c3c4d8868880c3009c03d800f00c2026c0c182c11dd60c647d8407b80f6003c009802680f7003c03d806081330fbc0b4409187de283441984ff0a4501ee30d80271bae029c02081c503960c3c4ec88b9104d010630d8dd7014e010419f807b0162100a03dc33f014e186c07c89d91171010679986a310920c7c16281590c36375c05389d911722c82007c027001e024404d86291416010403d8539016e036c0994091804e02f47c9861b0fee1a7403d85150132024422b8e050972071c0914099868214ac38b407b9f260db47eb844f0af1003e03d85670132003a05bc1cf0136060c0d386291f2623b42768fb11c6e0a6430440998bd602646cd400f80f6009c2b3800f0176130c25385590a6a29ea007c027001e01ec2b387f70bd602661878bd880f7009c7c981cf0ace188422a8a8b11c2129c04c80b70db201ec40140b78cbe144c08888528133026c775852506c501ee00781cf1516129c3108dd711c211543fb84a50d46121c27c8f93039e0c3c2028f11040a0b14196850d105602da020c0410572201a030c567053901060e78fcc807b00f4257402780c20104013851080c3009c09280610e56260c03c8a5310c101e630d824913d20264049856300f22c6437882370c9214ac1f4861080c3009c092804100c21d3c35f86d510121c2c39587650492158c05f8a070ce20cb41518ee700f60c8205fc72b0c5618cc39d886080c3009c3b78a288083009c09285670082018438782490212278c752835307d209c2030c027024a010412485e509461a8c1fb4041804e1caa01ec24f0de1009e01e81d70ba2009c2da8567008202ec16089db0d96114422c864301f2092411f40418602)))) (q (q (ReplayFast.packedGroup 6 0x59c0b58008806f093469a80051a720a1c686852d082e00bc063803702e60aa4042400389b60b74001803f02ce316c06e80451a1900fe14482d719ae093469a80051a72105c001802f018e02b4296818f008e34b401f8cfb00a234bc02c85090f7a1ccc0758ced00d2316a02cc0051a7202c424d81dc80a30aa42054047800a34e41268d35008e0a141b082ea808f001469c824d1a6a14b420b802f018e1f6a01fc1050285001662d803f050e343400180d519ae0014022c17319da01146e14005800a34bc1268d3501aa335c06f8d2b00060a1c68680a9005e102c389871d0e4a1e843c08d3d008e04ec18b85a319f603cc6834047849a34d406a8cd7000a34bc20587190e92037c695803f00060a1c68680a90d5a1aa406380ad178634b41b78361131606f4083821119f604c44c3403f850e00fc62d80d5030500fe62d8167000a34bc00182871a1a02a435686a9005e093469a80c7015a2f0c06f80d51a56335c01d840b01921c6438d871d0e921c143d087811a7a04ac696836104fe070415b8441020e01643f3400580060a1c68680a9005e093469a80c718b6037c06a80491a56335c03880051a6e1cb4698805d082a00fc023806919da05fc01b80c901061c4c0f7871f1a5a0a042928d3c808f0a1c6868c5b0092035466b80051a6e00fc06f8d2b000600bc023813b062e33ec68387eb04c5011e6958d0d1a5a0dbc4c4403f82ce05ac0b98d0719da12242d8400598b6035466b80df1a56000c1438d0d015200bc1268d35018e02b4297804702d601446838d330192104c043831b0002001401f8d28808f033c62d8003050e3434054824d1a6a0a5c3a587a101d2011c1c182fb1a6103a61268d35019e0a1c686800301520a5c3a2871518b6035466b80c7010902a60c6818b1a5a04ec67d404781aa335c00186a90d5e02a45e18039006e347c67680ff008d033e1438d0d00061ab435480ad178605240838cfa80a305cc02840c980061ab435486af178609644678d2880a3051c6764009941e341a001c00900a234c416b8cd718b603ec697824d1a6a037c695802f000634f43c0879b0e2a098a001c05d049a34d420a80c91a5a000c2d140c981ba343406f8d2b00e2033c3898262800700ec1268d3506f2105402e802f09b6032468384ed1a6604e43c98783000608bc1cf40c98076037468680df1a5600bc063816b08d603241ce827f01d203b423c8d2d19da04ac022811e81f73f8462d400381ba34341268d35082a00bc06380ad05fa0f8429384db088e1e6c39e87910e2a04f420d8225000634cc67684ed028e03ec683819102a904f606380ad044a021420d813c83df0cb41b080cf06de2362065c011012101461758009049a34d45e180b100a234ec01782a30cda39ec5188a650b4a1a3a028c59f1cf500261268d351a7200242968288801334e40048d3105ae335c144807100ba093469a8417005e031c0f78051049a34d420b8c5b01be34ac13f827b1a5a34a4156879b0f221c540658d3306fa107411040cb818e02bc30580cb1a3e3b8c129831905ea0222028cd3d00a20baa0f7c72f0ff50146038805d049a34d401782810cd61134144400985ba34e41268d35082e002438e87a10559002669c800905d234cc1c580a918b6037c06e8d2b1a1a0a0413d8d3d1a52182c6e080cb044a347c676810103de014217ac16b1a0d0ba61268d35082e0ab43cd879105d20bae69580df18b50ba61268d3504fe09ec6968d2905d60ba469742eb8272137c11042e981623b32004c00905bb335c16bc0d518b50ab6017824d1a6a031c223400980120a26686828781ba316a004c071049a34d469c8417005e02bc143877f0e5e00040048c5b01be34ac6db8d33010e0f8c129826104b217b468f8ee31a510a1e017824d1a6a031c3fd41dd9d9a34c202cc05919f504f667681471a6500be1268d3501620a1c0178d3b07a204f2017c287055a00bc69e413d9d9a34ba017c24d1a6a106414380c7016202b46db8d33077201dc017801d18b6077406f80d5027a34346958cd719f6098c14080590316369a143c24d1a6a316c69883c31fc234ba131c0cb1c5a347a126c0e118b5051e0b3816b1a0e03f40a3422f8ace040a110c3191a0d07462a6809b11f210ec11741b9868610320d1c15f0b79065e00888da832b23a41ca8196830f0a2c33c8e9f02e221f20b1c16307e105162678a048257065429241298026048e2858f4b049a0b6c24c8895067603043348617143e044409183db0c1604a40c3812b03a20b14254847502c2068c1108011202e23840a288af05e638f440282630f910516090820f050e06e468581450ea90a1e5e086dc844303040c38f4b049a142c19d86170246182c16d8a1f025604a444a8111041e19a4099822103723adc090888719d508865da86dc83a31a343c68374837317b417281d1037104ae24c8487025612a434b41d1851a109472c86e3080106e65de86dc830f0fa409141299e96048c060824d05b61264285833b02b20fa459081cb0189048e06082db0932142c19d812302b204a432089d909522fca094c0c10c2e375c306412382461a7c3fb41239e960b6c0608617049a1264285833b0c1a19040918161095203141ba80e505b9048e060860301820cec7a5850b05b6093c143837f06121a747494111a03203063d581870022) (q (ReplayFast.packedGroup 6 0x7c202ac50f00961a9c2788f310d4a00940ba81011c4e1c8c29f830d0242173c4f780550926181a025c0250a1e0404391820b005e25ec4db81210b9e27bc0258660804b143c1d9802480a30334028402580c60094038819f0e46018c4ef81251f2e143c58085f301ba0c344f78887181100964ef850f004a25ea038c06313be143c37b80258d4e0094278406380e2020c042850f0e461be437b86a70f5e066c7cb852b024a13c40318f5507b618ac08185b70bc2029c1868866814f2ad451c8aef15ba1b1c3eb85f4810b020c28786f70d4e13c479880710e46039406e830d0c0d020e0388083014e02bc05880d7018625ec77a86290109030e391866115d600e2053c19f0e463e5c28780a712aa10cc1eb81d2814f067c03880830e4625ec35387af0632074c7d880858e4600e2041c7231f2e020c06182928107038c28786f70df21a9c14a84f10866020a038d0190e46143c03884f509e21a9c37b802f12f60c640af8207136e1982038c50f00e21be44bd86a70f5e02141a8878c810b0e94287873480e34064359843300e21802041cf970a1e11d44aa85950f5d01c647186570e46049448b405588da13cc79084e50fc5011e49f80471e0a24da023c071008e01c415c80851272189402a893d0dae250435c892f120203ba02ac0710572029c041892500aa01c431281d701a9020e03882b9014e094c041805580aa2502038c071128202440e380ec80e302a403840a78b9618940538941010603563148684814f021449c80470c4a20bc181834510360b1c499848d123e1af4375892480e301c4041404b83e611b4790804b0f7101561a782db0d9e18942b3882f127e02140eb89391ba2035417b8f4b0c5608f432a81fd00aa029c15f40d5927e021449c80d50c5624b41a78dd1127a075c31287290f2e2e94075823d072a195466181fd0fba1fbc2654047927e0ae4023894101e70c4c0db40d585720d3c4da4047927e18942a682b903ae1ae471e80d5100620043ee8d93008e18bc49e892f073203be80b8930810b18942a6893f057203bc23d880310021f746c98085128218d402340858c4a15340eb86bb1b4207f429b80850eda022c151823d0ec103be49f86250a9a0ae423d88030fba03cc4a082f70c5603ba079c93f08f6200c3ee86250a9a0ae431a80ef8f8217da041c93f0d722494041893f01db06bc054892c80e324fc49680710122004414c8e3d0c56200439d86c11b2624e434f8e930e6224f2075c1c7174a18c4312408d87660492016c4690afd00ae28985150951006e2c38590803300643f890190c42006c046802b07d6009453e8758805700b4310802a812704cc5d9402d8c423c4c0164055845624da016c01b00aa1164228802d01f20c72016c01b0c420064016872a80ab0064310801b005a103402b80d701b201547e6872a80ab1884206801b00320234016805701b21a3434880550b3a16140638e1d0cd21b745c08b87170608cc0f0827d04461d443b182b51709023631083ef098a2944504861102c6058432189d906860232015c0171f1a00aa02ac621081a0e4c02b402d82be1d6200dd0170c4200b41f7801900aa1b7435188c90496009424385ef07ce0fac35184870d46232400d824b00fa0d0c1d68501120a1cac1f2820480ab13b4012402d8c421b7403e86210d421a8c34e842309e200b402a840c805b1a8427884230d3a1a8c03e802d00ab11541a18377090900b6350816909ee006418c862100ae036406b8ac080331884075801909fe406436e81db0fd200b413c8273012609041d883430d1900b600c86210dba1a840b4901903b6218c27f80eb005a090413681b8805b1fa435181db0c4209d418e809315e61a34228811501f20494421401981d6188427683e700321b7435187e9090e0c7c1918b110126116402a401981d60fac1f384ed00fe1884016801905c61c04243832316222c2c049827920320a2a075c49f10c60094310861280ab188413a82790a02091402a40e98c5e18a40e840db9cea0092043cf0515562a1c0438a77095a119c40187a50f12299206ac625019f075c0f340c98a9a03ba054c123001d021e7828aab066e1ad46cd82d0810b021449e404b809603f40bd811c810b021c41780850192191449c862b127e1aec05440c986aa188434681890f2902a604386cf105e02141aa816d0c4a154c49f801101521b5440487d90b2e086418980da8153021c367882f010a0d540b68625125e1b5c49c855305ee18ac1378932810f0214417893f012224dc30f8087127224ac48f830f043a08c40014087905e24fc04889370c3e24e44958087061a04942c48089123d0216042892b105e24fc04889370c3e247c173830f1272022610e8002810f18840488125126e257449183f50f5102164178085058a203a042c92d0a0606ba041c6250dd6247a038c32d065e1bbc495405986aa1e54310835709f9011e17885f7008b0cb4167403f88c6043201cc0391bfe083c2f583131a4d00e6615820300720abc61b40399bfe0b242f583131a9500de581802f8a1e25ec15086f68013134c1fe4005882a0f0c06684490109000e62d806b05ba001469c82871a1a093469a852d082e00bc0638071088e1e6c3cc879f0e2a1d240018285010a000401c872f1a3e316c6d68d2b054a0222001c03719da0a1c6868003015a) (ReplayFast.packedGroup 6 0x41645d80cb06b60ebc09241019176032c1ad834f024903fe18380ca81fb22ec0eb80fa81eb22ec0eb807700ea37041168d48819703f407f8889117603d400781011222032c08281078cca22a2065c0ff1176222407a800f119a1afc06582b2820b03fc45d888901ea003c0808911119a1afc06586d50b8a040a080c88901fa03fc07a88bb001e032c71e85b503ae05e445485c710c903fe80c80fc81f322ec35c808501f103f607e80cb117621146c888f481fb22ec06580fd11761af435f80f5118d03f67ca86d50bae266207ac8bb0196004436c888901fa03d408880ce81fb22ec44480a91176032c00880fb819e1b6207cc8bb0daa26e42da81d702f222a207ac8bb0196004407a86bd11dd03d636a88ba8197032c4598019202e200c3da80f180e601dc07840cb9112032c45d800f1e0a2292078c8931da22272065c8891006032c077c1230c49032e3ee8053060a3be2029c8bb00ee01d433d8084809f06146cd4041864e215201ec59d05dd00ce1298091008204a4019803d1231010601e8033121500f6020803d065602a4007808510061f34129856701dd010601e800f04a604a201ec0f90082172c01e9017010d0106019803d003e094c009804108ca236c196804f00a60c7c16d831080a7094c01e80450066007c009804102a230f43be895e809f00cc01e801f04a6004c02084650a36013a020c46d0796057c4b48053163100f6020803d00660cac12985670196261404288030f9a048c077c0f101a9032e01e82530252010601e832700660114195825312de295452180850e52042c16d81ac807b00cc0078253064e086c49a8c4d193a1ae42e885750da500ce06580fb008a30c407782530e520c9c44582530db2202c3e388090e160244367847f069e2e945d380af049e056c04b843b007a00cc0208c4c812f19bc07a85308067186c2048411012e00ca07dc0ef01f3094c39540ef808a003c00880ef183a1b62077c00f002203bc05782f70c56200c40487cd0fba1c2c63b884701f220ec07d875f134903ee00782f70c5603bc05788090e16097c42340f98c4a1cdc06a40ef801e011400882f70c56287c312854d183a1b6438488030fba1bea076c6211c6903ae42180e9804e19da019c07f0065039610e8a2e81b7036c7f0829b05c1036e0e1831507a5035e1b882670639033e0678f050871033e31281131286036c067813501ae033c06d89f30976249c0a5892881b7159c02384cf0205033e61880af02260ae435a80cf0dba188c19c40cf81ae036c06786b9024d036e25383950341035e06b81d7022612d401284a708da3cd43338395107e049c41284b681af1b9c41f40d58c4a075c7cc40cd80221b52061c2af017d02b6056819c817f17b416640b18b9619ba057c087157d02b6328894a8157157405540a7815a123201dc1230369001601d80048137073c455833b1e96142c091826b1c6e301c1258159067206fc17f82ca81333c1452f408d930608342164085802238f2041c28b02c901c60be8ae8808b018c022808315422a8c4d080591466003c1878a9b0696177c54e821d0109016655180831542011400880711536048c80b80190c4a01645464085936229d40014083808a2a8c041800f02a5020e0418625008a22540314083954601c454d80850bda018c02281d70c521a1455282f7008e051431586d91082202202cca5d14de00843a04045808a268201fc7a50f6a00fa022c04500b22a842ed8a5c808b2a8c02c8083011a129c55080711536011454e8a4900c6164c36c88090e16200c3e689830c4a3f0409f847c811b020c0428071153629240228a9d00c6260c312859300c62e9412288a115fa07fc5468a6f08c629746188810810b01c454d80911545020e5528a4900b22a8403180830c4a164c47180e91535020e0228a9d010618ac329805915422924031859311c6026c04c82491536268473b81fd055e20c40ca4083808a2a7439d806280b3018c0228a9d13c6189452e8aa303ae405c53780210d2a406454d4045808a26842e48a5c808b16145248059154a2a8c0a688011b26011451986810c56018c0928ab901222a6a022c063010a2a84311858500b22a8c0a688030fba2a9452480450c4a020c14c862b00c6228416d824915721b0478b8a9b0d561a7c352875f03fa09dc2c9815b012a2712022c5530c6a17dc0228d98810b161402c8aa3029a20046c988030fba2a94398808305b62fd4312408380c601e619686ee80b32a8c35d86d510061f3403c8aa100c6188c450858d11c6366c04d8a9b0fd209e42a5809103fa0d54367856d1f320e54312863f13ce05b402c835707d22c2a03cca5d1492018c0388a9b00f218940418fc3128629ba041c0790c4a018c3e587cd0faa1fbc7d985c107b610ec128859280f3018c03c81fd08421f44404847b154501c6471806395461ce47828a9b0ae604a4007405586821b3437a864f14d60b6c025cc67102500de021806b1fc206a2017c2e7046100962878025103e1c8c046802f0e46210a017c0250b521584017846d09a900be0128abd0cb6143c50a8f970f5e06940ef402588e600942a785430a1e2384227802f0d4e1a741e6402f805e19844bd40259f2e143c012804b039a05dc3d784f50d4e00bc05f80368097143c02586a709e21ebc02a85410f1a0d4437c80db042e))) (q (q (ReplayFast.packedGroup 6 0x340098015061e043a00dc0b70019005e1a0800d09660056020800d1f7e00540e282f703961dda00ac015001a0bdc7df834510363e3c00b8899034e2cea00ac129001b006c017800d002a0d040848a0b00be191a00bc295106d0056006803d13b60b043658623006a0d0411f8fcd008a1eca006c00d001e0ed2006c017004600a400a8fbf068a00341ba4015802e00f400a801d020608046e28060802b040c01e802f1036005c1e080151fc2135c1704015807a00445cb801480530bdc00b845d003600a4018802b0852046a015c81b143e0b1431083f300ad00a6367858102460b6c34c4023802e006c059811a802f00bc01e802b0052005c03f821500463e1c05a402b805e0c0c17b8fbf1036004401e8103007600ac49085a10b5a0a5406c80df0c3607a43048b971eed00ee0178fbf068a00f4081853b0a7a036a017c01b005e00ec025402f805e19641a383410aee307c05386c8805f00bc025c6cd08b500be00d86d71f7e01541a6802f057d00f62f385eb0682374200dc341183e2514012801b00e61bd4187801102463d2c16d82d30fc2033c0258245007a12f435a84d317d101ce00d85a6800b0014649406b80d6265a038c2c3111901be0698417033201ba029c0d3082e014a037cec300a501ae0dd8a28805b00b41064069819a1af400886d9019e01a435d8a831076071c61e4069802238f43c580cc80cf11fc067400b8016112a031c00b00cd014e005872680a3128410f809c808f179c80c85e8808b163c7e640358c9a0aec345402f8106142a00ac04102522162002c01500d6037468980df1a9603846b080c70086337c6ac805d082a371471680691fc200d46938cef1aa61ba413083f9000a011c4cc8051054e06ca00dc6cf061e307c34e837306e2006c031802f06e60dc407186a9008a1aa406b87fe805f1a7436e805300361b34367802f06e20dcc60f869d0486018c2db814110cd018e15e86790df2145c58b40538d9e28f4367805280371b34367802f06e20dcc60f801b039205043ae8f050b6e178c4338a3d00a7003c51a404585960a3c18e401b8d9a1b3c017800306e20a8c35b801b09f21be4315804500a626c4031806f03ee27f4573406f80de275c5b585d913f901be04489a90b7e27f2031c0530d9e1b34017801b06e626c436786cd0006011400781b10282238c2db85e310ce2b842998ad680a71b3c366802f0006006c022837109f21be414a837301c63a84165863f019e075c0fc4045956a0a7c03884fb00a5006e02289ab0d9a1b3c0178003008a0dcc0d8801b00de018c10e8a3c808b1b3c3668373036201bc362804480c71b3455a80630a662a42037c02f1506000c072899c80a72b7404489ce80371b3c36689b100de003c039801b00a62d4a00dc9b103621b3435b801b139a2d3c5ab85d9030221fa00dc62713621b3400d40738d9e01bc0d886cd00e61b1456f89d101122d72039c6cf00de003c4d881b10d9a14cc039805316c501ce36686a50d5201cc06b883480e726c42f4406f93621b3455a80530c4e006e2f480030d9a1a942be807300f6006c376806e80e736bc1dd806f9ad2162c6ab40538d9a16dc2f180531ad201ec6d740538d9a16dc2f18d690dda006a020c30305ee0d147df881b1e96048c1d880a70671006630d88e31f622a9c3f48186801b075457b400b81960c9c45d80751006002c06686bd10f2002c00c81c7117601d44018077001701d440180190bda22ec005800d0d7e1b542da85cb0b7e22a42ae80530702010411a802d011a01bc039886a80df032c00680750082014c039881900321a043158ab910a90106029800b1176032c006807510061afc36a85bf1152172c40c801910f6260c39d88e712210036039885e801701cc42f807300ea206400c80cb00de0cbc34084070c56002c0428ab90081002e03a8803019622ec6c6877b0ed600642f6809f001a002c05280a1014618dc3f287790e661d443b3822305da125409b8149087a0d92042c8bb00ea200c23d886480df22ec03a88030d7e1b5403788a90b8a223a037c0731352006445d807510061afc36a85b500e601bc30b87a710d501ce03a8803117601cc04286bf0daa177447288bb019601d440180850d7e1b542ee8019137222a42ae88190d020c9c31586c110e90216042807300ea200c46b80f911a5021603988bb00ea200c2ec843f1c7a235a039c8bb00ea200c1af8073003222ec03a88031372041a03bc085118101d607f894301fe1ed4078801900de218a029c3270195006600c88bb03ae18940298ee08033189445d81d70032014e3ef880501f5006604588bb01960d6c092801900a6230200cc01900e7021c45d40199176032c1ad8125011603f4454807700ea040434980cd10061ed400c80f50c5617e200cc07300ee244400c88fd090623ba080c07700ea17ea07ac6211176032c1ad81250da201bc35985550f0e177c4168229005a16ac11381e504ae3ab410980f50cea1a3a07ec07700ea0f62045c1050d66040445480fd10061f7445d80cb00ea0434193808b07021b72086d01900ee01d41ec8914820b040445480fd10061f7445d80cb06b6049403b8075121a154c1a781d90bf9040607e8803114a22ec065835b024a04045d388bb01960d6c09282db18a6117c3da807300ee041427c84eb09d22272085c2450505) (ReplayFast.packedGroup 6 0xcc58288dd160e02fc62b8f3917ee0a9c037400b801a003c0058015003615a464b401b802a002c00689430071002e00a8943004a006c00a800d05b60d3c192831f02b6046400583130f6d01160e3803c8067003c78289a2801f00a40158045001e01a44008d9310061f743e6801105ca00341ad80330092012c2a68f9919a21ae4317870314423ce40c984f9033207ac1ed870708be1374023404b808a00cc007804b110200b4468404b808a0304007404980660114007806910061f340088ce31f320304513404789e20082019c033010e0114007806910061f34023800901a9011e022800f001a334431780ee806702bc0198045001e01a4404870b002231dc00689ac80670114007801100d220046c988090e16409427c808718ee02c421d804500660db419e40458e5602f42b38043804e00e2020c04112862d02020cb7b14ed002600487f6807f0024358403d9e0a00de0488004803f18fc3794005800a325c4a18005003e00540928a7101d6325c26181a3006e008401f8802806f380447540058056001201ac0090bc9009e0048f32800b003c4d185eb003e17741878004804300240108af1004d00c601d89e8805f0ccc3ba8052805b0cec0098f111c6e133416d8f4b0a161a64134815b013617c2015c0091d2500a60048d9a80430084013cf05151d008654b8567004e25dc00487c900d2200c3ee8329151e291c00680a91e962a64312823d1986288431580af0d96205c1b1401d85ca03a2005c00905b61b3c5d2810b0d61002600486db006d0026005800908aa007401040098042007c00580090db602e43468b9107920f3c5c7812f1719008635a802c803b1ad4010400b805222dc5cb4009803a002c004801f0d6602746ff87e90c7a075c2ea401d80161acc017838880171acc00585e7013a2e5c06f80431b5a36ac00e83bd17c238ac01e400b8016002435986b5006217ac3f4820f00562e0409980f7005900ae06f802a805b13545c9400b8d661a7c36d88a31b6e18347368b971bfe075c3f4820f02662e02004c6b304a6083c7368253005a002401a86b30bd619f433485e70b6a007c34f869d0d6a2de45c88b81173204cc20c801505e62e2402085b3171e0a4402e83c91c9235e45c9836716fe13445c580d10a3e149c146800a80831b6c6db8239081100d601a86b31bfe011402881d702662e6c0218b80801300b412986b30062002402080471bfe014433f81d7114604cc3e98b80808f094c0048031179e096c5df404180621acc04e8035973e010c5cb400981ce1acc14782cb0012039c14782cb0cfe00c434f869d114616ac6db81f51edd00b612986b3010200d4147802d01ce00c402082cb0cfe228c004c09d001100b64588253006a0a3c35a802d1af2151c0108265177500b601686b502262f5a022c6b30d3e1a742da8dff013a053c603812d0b5d010636d81e2807b007c35986b50db62f945cb83c317be0a742648049048d00d601a806d170a09745c040098d6a11543438008806b020436d81e3007a00d400f83c50d6a010412e84d51775010635a84d5179900f65dc825d179500d65db825d179100c635988ac805f19f42f5402d8d66083c049402b8db606aa014c6b31bfd007e533802b003e185c30e86190176048c64e401f94ce00bc01480691002364c40187cd006a00b436f80310056299c00f82491e0a297c01486ef00760cb44f4854903fa00442b540299e0a00a4533403b811e025437782db022a3c5c3f6815b137d00d664e802f805600bc533403194ce00ac37e802f81520262015c62514ce00b40158b3301320ae437e8f4b048208f4285833b00d2200c3ee87cd03ae3f047cc8a211da60e540fe8a6507b618840388eeb101a36f423a402d8132159c502402b94ce026415c806910061f743e681d70c4a15347e08f99072a07f42e680bc8053024452f4025801a1caa011c6190aae2a7c2f4802c802b3c1400a800d0046006c03488030fba19740648676804700540068023038e1caa011c00d002a03aa00bc07d00fe3aaa00ac015002e008c014800d05be00e2011c0150036013c00680912032325a00ac02308fe0052011c015001a071c7828038802b005c0068729002e0b6400a800d062608da00acf0500d2200c404870b0f9a004400a8a770c4a29c406a813f1f81005600b801100d2200c57e834f10161f1c404870b002a01640578097088600fc52d4017802e008c01280298056006c794800d1306238c014402b8036260c47187f2805317844144025804a0244012801b0f56003464b40258046009403488030f4a1ed41a783b3174e13e40a88029005600bc2718df908c62cda017c34f174e0ecc27c802500d2200c3d287b502a200a40158023152900ae00a86f50c56054403488090e16200c3da8011004a0034193867104aa138c15540298052296c50b8a1b0f123c1450e402987f6138a011c003004600a41aa8303002a22d480c84c10bca076c3f48b03018a01340478a4e8047008c00d4029a032000c006806708fe1a6a001c00d00061caa011c63f11f6199402340038006005e00680f28007000c013800d0ced000e006801b130607b4185800300ca01aa00ac0150d9e006c3668ab51e0a005c5448aad0c4a07ec533401b801a049200bca790d9e0034092869d1e52313200ac69d0fed0036782801b002e)) (q (ReplayFast.packedGroup 4 0x2a040088863004100462828079032d002e00388e3006d001e0078f05076900160078f05000a0b6c000855d000e1b4401f806910061ed40088f05001e005c448801302ae002c00a80390bd6003428d84d71b110056010845f0962180a009c01700021574368803f08be01a440187b51e0a003c00a801b0c7a180c55883db0026008200bc0010da2001c2ae803f1e0a007400d861b0aba005c31e84551562045c07684a5024611dc20f8481053a09c200ed017003700040038f05024600e2003c0070001004e0ae84e080173c14000800f09f2057400f85eb0159001e2ae86d11b3a00fa000cf050002004c00783b48003002c3128035015e075c71e88011b26202438586b904a6004c0198bf7017e315c3178f3901860ac415384170332000419982e50d860072000ce3d10121d5c00787710ee61d34031805b0002001c104823a8027075c019800f0056006c1ad800b0d7238f4401880910021ed43858d93006e0b9401280130a1622ac0a88021005a010447f8b6717ee02fc62b8f390a0e0a9c01740418dca31443178040805b075c71e88030f6a003c5b28c5112862cfa009c02b003600dc009802580523e4c016400b801e002c557401b8016003c55780330056006c04380c30c49006e35c802b024a01a44008d9310121c2c172800f03ae) (ReplayFast.packedGroup 2 0x148001001200a40014001800205ba001c001017a0b52000c0010006009c0068005008a00f401c80231749000e001800500023c1401b8123120e001c30e8249006200ec31d828b15d60064307883102e202aa003c0011e0a00dc09180428007001c000800b00063c140078aaf114e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25034 : (runProg 6 (evenMask 217) (s25034,get4 s25034 0) p25034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h110 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z871,(R (R (R Z5206 u26 26) u90 90) u124 124),Z871,Z871⟩,⟨(R u102 Z1962 102),(R Z6733 u4 4),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2748⟩,⟨⟨Z247,Z4240,Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6835 u4 4),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2916⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5617 u107 107),Z1389,Z1389⟩,⟨Z2405,(R Z7255 u28 28),Z2405,Z2405⟩,Z3321⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4949 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),(R Z5974 u4 4),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,Z7825,Z2611,Z2611⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3895 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z5291,Z938,Z938⟩,⟨(R u7 Z1995 7),(R Z6753 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4288 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z5400 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z6858 u4 4),Z2210,Z2210⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4755 u76 76) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5691 u100 100) u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2451,Z7510,Z2451,Z2451⟩,Z3384⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1743 102),Z6114,(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2649,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2038,(R Z6789 u4 4),Z2038,Z2038⟩,Z2854⟩,⟨⟨(R u71 Z331 71),(R (R Z4311 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1223,(R (R Z5416 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2255,(R Z6876 u4 4),Z2255,Z2255⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1583 93),Z5776,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7614,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3447⟩,⟨⟨Z782,(R (R Z5132 u84 84) u100 100),Z782,Z782⟩,⟨(R Z1817 u107 107),Z6398,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2672,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z6813 u4 4),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2874⟩,⟨⟨(R u71 Z367 71),(R Z4486 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5482,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7064,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3230⟩,⟨⟨(R u93 Z641 93),(R (R Z4899 u76 76) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1614,(R Z5830 u124 124),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z7761 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩,⟨⟨(R u1 Z814 1),(R Z5182 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z6646,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2713 u100 100) u124 124),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z889 u26 26),Z5239,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6738 u4 4) u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z2758⟩,⟨⟨(R Z271 u38 38),(R (R Z4263 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R (R Z6840 u4 4) u28 28),Z2177,Z2177⟩,(R Z2925 u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4666 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5663 u100 100) u107 107),Z1393,Z1393⟩,⟨Z2423,(R Z7358 u28 28),Z2423,Z2423⟩,Z3328⟩,⟨⟨(R u7 Z707 7),(R Z4979 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R Z5990 u4 4) u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7849,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5314 u26 26) u90 90),Z961,Z961⟩,⟨(R u71 Z2010 71),(R Z6759 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4295 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,(R (R Z5404 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2243,(R Z6863 u4 4),Z2243,Z2243⟩,(R u121 Z2957 121)⟩,⟨⟨Z493,(R Z4783 u76 76),Z493,Z493⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5700 u100 100) u124 124),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2459,(R Z7568 u28 28),Z2459,Z2459⟩,Z3390⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),Z6166,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2660,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1058 93),(R (R Z5345 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2053 u38 38),(R Z6794 u4 4),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z2858⟩,⟨⟨(R u7 Z336 7),Z4338,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R Z5449 u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2259,(R Z6880 u4 4),Z2259,Z2259⟩,(R u57 Z3033 57)⟩,⟨⟨Z553,(R (R Z4843 u76 76) u100 100),Z553,Z553⟩,⟨Z1589,(R Z5790 u107 107),Z1589,Z1589⟩,⟨Z2507,Z7676,Z2507,Z2507⟩,Z3472⟩,⟨⟨Z794,(R Z5151 u84 84),Z794,Z794⟩,⟨Z1823,Z6462,Z1823,Z1823⟩,Z2676,Z3763⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4182 u84 84) u124 124),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1105,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z6817 u4 4),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2878⟩,⟨⟨Z387,Z4578,Z387,Z387⟩,⟨Z1358,(R Z5492 u124 124),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z7086,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4914 u84 84),Z653,Z653⟩,⟨Z1638,Z5842,Z1638,Z1638⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7766 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3560⟩,⟨⟨(R u1 Z827 1),(R Z5191 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1900 102),Z6694,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z5250 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6742 u4 4),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u102 Z288 102),(R (R Z4274 u26 26) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1161 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),(R (R Z6845 u4 4) u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z2930 u128 128)⟩,⟨⟨Z453,Z4691,Z453,Z453⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5672 u100 100) u107 107),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2431,(R Z7450 u28 28),Z2431,Z2431⟩,Z3341⟩,⟨⟨(R u7 Z716 7),(R (R Z5061 u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z6010 u4 4),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z5319 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z6769 u4 4) u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2829⟩,⟨⟨(R u71 Z322 71),(R (R Z4300 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1201,(R (R Z5408 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2247,(R Z6867 u4 4),Z2247,Z2247⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z503,(R (R (R Z4789 u26 26) u76 76) u90 90),Z503,Z503⟩,⟨Z1571,(R Z5753 u107 107),Z1571,Z1571⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7590 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3424⟩,⟨⟨Z758,(R Z5095 u84 84),Z758,Z758⟩,⟨Z1770,Z6342,Z1770,Z1770⟩,Z2664,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R (R Z5349 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u102 Z2059 102),(R Z6801 u4 4),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z2863⟩,⟨⟨(R u7 Z343 7),Z4358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1234 u84 84),(R Z5453 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6928,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,(R u121 Z3059 121)⟩,⟨⟨Z599,(R Z4861 u76 76),Z599,Z599⟩,⟨(R u93 Z1594 93),(R (R Z5800 u107 107) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2516 57),(R Z7739 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3501⟩,⟨⟨Z804,(R Z5165 u84 84),Z804,Z804⟩,⟨Z1830,Z6502,Z1830,Z1830⟩,Z2680,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5376 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6824 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u1 Z396 1),(R Z4602 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z5588 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7164,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3257⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5855 u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7801,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3609⟩,⟨⟨(R u65 Z845 65),(R (R Z5198 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,(R Z6723 u4 4),Z1914,Z1914⟩,Z2735,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5276,Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z6746 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1169 71),(R (R Z5396 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z6851 u4 4),Z2204,Z2204⟩,(R u57 Z2945 57)⟩,⟨⟨Z473,Z4726,Z473,Z473⟩,⟨(R u93 Z1487 93),(R Z5680 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2443,Z7464,Z2443,Z2443⟩,Z3376⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z6026 u4 4),Z1726,Z1726⟩,Z2637,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4018 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R Z5323 u26 26) u90 90),Z983,Z983⟩,⟨(R u71 Z2023 71),(R (R Z6783 u4 4) u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2849⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4306 u26 26) u90 90) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5412 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2251,(R Z6871 u4 4),Z2251,Z2251⟩,(R u57 Z3019 57)⟩,⟨⟨Z519,(R (R (R Z4794 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨(R Z1579 u29 29),(R (R Z5759 u107 107) u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2485,(R Z7594 u28 28),Z2485,Z2485⟩,Z3437⟩,⟨⟨Z774,(R Z5121 u84 84),Z774,Z774⟩,⟨(R (R Z1813 u100 100) u107 107),Z6374,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2668,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1079,Z1079⟩,⟨(R u102 Z2072 102),(R Z6807 u4 4),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2868⟩,⟨⟨(R u71 Z363 71),(R Z4423 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5476 u107 107),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6980,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u93 Z628 93),(R (R Z4871 u76 76) u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1604,(R (R Z5816 u107 107) u124 124),Z1604,Z1604⟩,⟨(R u121 Z2541 121),(R Z7752 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩,⟨⟨Z808,(R (R Z5176 u84 84) u124 124),Z808,Z808⟩,⟨(R Z1843 u4 4),(R Z6562 u28 28),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2684,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5380 u26 26) u90 90) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z6831 u4 4),Z2136,Z2136⟩,Z2908⟩,⟨⟨(R u1 Z404 1),(R (R Z4614 u107 107) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,(R Z5608 u107 107),Z1378,Z1378⟩,⟨Z2401,Z7206,Z2401,Z2401⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z680,(R (R Z4945 u26 26) u90 90),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5954 u4 4),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7812,Z2602,Z2602⟩,Z3613⟩,⟨⟨(R u65 Z856 65),(R (R Z5202 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1954 102),(R Z6728 u4 4),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z2743 u54 54) u61 61),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5207 u26 26) u90 90),Z877,Z877⟩,⟨(R u102 Z1963 102),(R Z6734 u4 4),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2749⟩,⟨⟨Z268,(R (R Z4255 u26 26) u90 90),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6836 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z2917⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5636 u124 124),Z1390,Z1390⟩,⟨Z2407,Z7294,Z2407,Z2407⟩,Z3323⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4950 u26 26) u90 90) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5978 u4 4),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2612,Z7827,Z2612,Z2612⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5298,Z940,Z940⟩,⟨(R u7 Z1996 7),(R (R Z6754 u4 4) u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z4290 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R (R Z5401 u26 26) u90 90) u124 124),Z1182,Z1182⟩,⟨Z2212,(R Z6859 u4 4),Z2212,Z2212⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4761 u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5693 u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z7520,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3385⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1744 102),(R Z6130 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2652,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4038 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R (R Z5342 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2047,(R Z6790 u4 4),Z2047,Z2047⟩,Z2855⟩,⟨⟨(R u71 Z332 71),(R (R Z4312 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1224,(R (R (R Z5417 u26 26) u90 90) u124 124),Z1224,Z1224⟩,⟨Z2256,(R Z6877 u4 4),Z2256,Z2256⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z545 u107 107),(R (R Z4839 u76 76) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1585,Z5778,Z1585,Z1585⟩,⟨(R (R Z2503 u110 110) u128 128),Z7641,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3469⟩,⟨⟨Z783,(R (R Z5133 u84 84) u100 100),Z783,Z783⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,Z2673,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1090 30),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2089 57),(R Z6814 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2875⟩,⟨⟨(R u71 Z368 71),(R Z4498 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5486 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7077,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3231⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u30 Z1620 30),Z5838,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2550 121),(R Z7763 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3547⟩,⟨⟨(R u1 Z817 1),(R Z5184 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),Z6674,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2714 u84 84) u124 124),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,Z5244,Z909,Z909⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6739 u4 4),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z2761⟩,⟨⟨Z285,(R (R Z4264 u26 26) u90 90),Z285,Z285⟩,⟨(R u7 Z1148 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),(R (R Z6841 u4 4) u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z431 65),Z4670,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5665 u100 100),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2426,Z7402,Z2426,Z2426⟩,Z3335⟩,⟨⟨(R u7 Z710 7),(R Z4982 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5994 u4 4),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3652⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5315 u26 26) u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),(R Z6760 u4 4),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2825⟩,⟨⟨(R u71 Z319 71),(R (R Z4297 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,(R (R Z5405 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2244,(R Z6864 u4 4),Z2244,Z2244⟩,(R u121 Z2961 121)⟩,⟨⟨Z496,(R (R (R Z4784 u26 26) u76 76) u90 90),Z496,Z496⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5703 u100 100) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,(R Z7578 u28 28),Z2461,Z2461⟩,Z3412⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z6194 u28 28),Z1758,Z1758⟩,Z2661,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4057 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1060 93),(R (R Z5346 u26 26) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2054 u38 38),(R Z6795 u4 4),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z2859⟩,⟨⟨(R u7 Z337 7),Z4342,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R Z5450 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2260,(R Z6881 u4 4),Z2260,Z2260⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4845 u76 76) u100 100),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u93 Z1590 93),(R Z5793 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2509 57),(R Z7695 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩,⟨⟨Z798,(R Z5156 u84 84),Z798,Z798⟩,⟨Z1824,Z6466,Z1824,Z1824⟩,Z2677,Z3775⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4187 u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1106,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1106,Z1106⟩,⟨(R u57 Z2102 57),(R Z6818 u4 4),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2888⟩,⟨⟨(R u1 Z389 1),(R Z4582 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,Z5498,Z1361,Z1361⟩,⟨Z2334,Z7094,Z2334,Z2334⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z654,(R (R Z4921 u26 26) u90 90),Z654,Z654⟩,⟨Z1640,Z5844,Z1640,Z1640⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7768 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3574⟩,⟨⟨(R u1 Z828 1),(R (R Z5193 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1902 102),Z6702,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5252 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6743 u4 4),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u102 Z289 102),(R (R Z4275 u26 26) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1163 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R (R Z6846 u4 4) u28 28),Z2194,Z2194⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z461 u26 26),(R Z4702 u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5673 u100 100) u107 107),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2435,(R Z7451 u28 28),Z2435,Z2435⟩,Z3372⟩,⟨⟨(R u7 Z719 7),(R (R Z5071 u84 84) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z6014 u4 4),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2633,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5320 u26 26) u90 90),Z971,Z971⟩,⟨(R u71 Z2019 71),(R Z6772 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2830⟩,⟨⟨(R u71 Z324 71),(R (R Z4303 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5409 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2248,(R Z6868 u4 4),Z2248,Z2248⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z509,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z509,Z509⟩,⟨(R Z1574 u29 29),(R Z5754 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7591 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3425⟩,⟨⟨Z765,(R (R Z5115 u84 84) u100 100),Z765,Z765⟩,⟨Z1771,(R Z6362 u28 28),Z1771,Z1771⟩,Z2665,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4122 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5350 u26 26) u90 90) u124 124),Z1076,Z1076⟩,⟨Z2064,(R Z6802 u4 4),Z2064,Z2064⟩,Z2864⟩,⟨⟨(R u7 Z344 7),Z4359,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5473 u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6942,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z620 u29 29),(R (R Z4866 u76 76) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1595 93),(R Z5802 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2518 57),(R Z7746 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩,⟨⟨(R Z805 u76 76),(R (R Z5170 u84 84) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1832,Z6526,Z1832,Z1832⟩,Z2681,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4192 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5377 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6825 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4610 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z5591 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7168,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z663,(R (R Z4942 u26 26) u90 90),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5860 u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2589,Z7808,Z2589,Z2589⟩,Z3610⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,(R Z6724 u4 4),Z1923,Z1923⟩,Z2738,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5277 u107 107),Z922,Z922⟩,⟨(R u7 Z1990 7),(R Z6747 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u102 Z293 102),(R (R Z4281 u26 26) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1171 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z6852 u4 4),Z2207,Z2207⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z484,(R (R Z4733 u76 76) u84 84),Z484,Z484⟩,⟨(R u93 Z1490 93),(R Z5681 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2448 u107 107),Z7465,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3378⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,Z6046,Z1732,Z1732⟩,Z2645,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5324 u26 26) u90 90),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2030,(R Z6785 u4 4),Z2030,Z2030⟩,Z2850⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4307 u26 26) u90 90) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R (R (R Z5413 u26 26) u90 90) u124 124),Z1212,Z1212⟩,⟨Z2252,(R Z6872 u4 4),Z2252,Z2252⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1580 93),Z5765,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2487,(R Z7595 u28 28),Z2487,Z2487⟩,Z3441⟩,⟨⟨Z777,(R (R Z5128 u84 84) u100 100),Z777,Z777⟩,⟨(R Z1814 u100 100),Z6386,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2669,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2076,(R (R Z6808 u4 4) u28 28),Z2076,Z2076⟩,Z2869⟩,⟨⟨(R u71 Z364 71),(R Z4434 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5478 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,(R u126 Z3204 126)⟩,⟨⟨(R u93 Z631 93),(R (R Z4872 u76 76) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1606,Z5817,Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z7753 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3521⟩,⟨⟨(R Z809 u76 76),(R Z5178 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z6594,Z1871,Z1871⟩,Z2685,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4231,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z6832 u4 4),Z2151,Z2151⟩,Z2910⟩,⟨⟨(R u65 Z415 65),(R Z4618 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5609,Z1379,Z1379⟩,⟨Z2402,(R Z7217 u28 28),Z2402,Z2402⟩,(R Z3263 u125 125)⟩,⟨⟨Z683,(R (R Z4946 u26 26) u90 90),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5958 u4 4),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z7813,Z2605,Z2605⟩,Z3615⟩,⟨⟨Z859,(R (R Z5203 u26 26) u90 90),Z859,Z859⟩,⟨(R u102 Z1956 102),(R Z6729 u4 4),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R Z2744 u54 54) u61 61),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,(R Z5210 u100 100),Z883,Z883⟩,⟨(R u102 Z1966 102),(R Z6735 u4 4),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2755⟩,⟨⟨(R Z269 u38 38),(R (R Z4261 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1143 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R Z6837 u4 4),Z2166,Z2166⟩,Z2920⟩,⟨⟨(R u65 Z427 65),Z4658,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5639,Z1391,Z1391⟩,⟨Z2413,Z7303,Z2413,Z2413⟩,Z3326⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4951 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5982 u4 4),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7828,Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5301 u124 124),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z6756 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u7 Z310 7),(R (R Z4291 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1184,(R (R Z5402 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2213,(R Z6860 u4 4),Z2213,Z2213⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5696 u100 100) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2453 u107 107),(R Z7527 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3386⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),Z6134,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2656,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4039 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2050,(R Z6791 u4 4),Z2050,Z2050⟩,Z2856⟩,⟨⟨(R u71 Z333 71),(R Z4334 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1228,(R Z5431 u100 100),Z1228,Z1228⟩,⟨Z2257,(R Z6878 u4 4),Z2257,Z2257⟩,(R u57 Z3031 57)⟩,⟨⟨Z547,(R (R (R Z4840 u76 76) u100 100) u107 107),Z547,Z547⟩,⟨Z1586,Z5782,Z1586,Z1586⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7648 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3470⟩,⟨⟨Z787,(R (R (R Z5136 u84 84) u100 100) u124 124),Z787,Z787⟩,⟨Z1820,Z6438,Z1820,Z1820⟩,Z2674,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1093 30),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2095 57),(R Z6815 u4 4),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2876⟩,⟨⟨(R u71 Z369 71),(R Z4511 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z7078,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z647,(R Z4908 u84 84),Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),Z5839,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7764 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3550⟩,⟨⟨(R u1 Z823 1),(R (R Z5185 u84 84) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1898 102),Z6682,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R (R Z2715 u84 84) u100 100),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5248 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6740 u4 4),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1149 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),(R (R Z6843 u4 4) u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z2928 u128 128)⟩,⟨⟨Z440,Z4679,Z440,Z440⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5666 u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2429,(R Z7413 u28 28),Z2429,Z2429⟩,Z3337⟩,⟨⟨(R u7 Z713 7),(R Z4996 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5998 u4 4),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2626,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5317 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6761 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2826⟩,⟨⟨(R u71 Z320 71),(R (R Z4298 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R (R (R Z5406 u26 26) u90 90) u124 124),Z1197,Z1197⟩,⟨Z2245,(R Z6865 u4 4),Z2245,Z2245⟩,(R u121 Z2962 121)⟩,⟨⟨Z499,(R (R (R Z4786 u26 26) u76 76) u90 90),Z499,Z499⟩,⟨Z1553,(R Z5706 u100 100),Z1553,Z1553⟩,⟨Z2463,(R Z7588 u28 28),Z2463,Z2463⟩,Z3415⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),Z6222,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2662,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4058 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),(R (R Z5347 u26 26) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2055,(R Z6798 u4 4),Z2055,Z2055⟩,Z2860⟩,⟨⟨(R u7 Z338 7),Z4347,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R Z5451 u100 100),Z1232,Z1232⟩,⟨Z2261,(R Z6883 u4 4),Z2261,Z2261⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R (R Z4847 u76 76) u100 100) u124 124),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u93 Z1591 93),(R Z5796 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2512 57),Z7698,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3491⟩,⟨⟨Z799,(R (R Z5160 u84 84) u107 107),Z799,Z799⟩,⟨Z1826,Z6478,Z1826,Z1826⟩,Z2678,Z3776⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4189 u26 26) u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1108,(R (R Z5374 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z6819 u4 4) u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2897⟩,⟨⟨(R u1 Z392 1),(R Z4594 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1362 u28 28),Z5505,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R Z7097 u28 28),Z2336,Z2336⟩,Z3254⟩,⟨⟨(R u30 Z655 30),(R (R Z4937 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1649,(R Z5845 u124 124),Z1649,Z1649⟩,⟨(R Z2584 u58 58),Z7798,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z5195 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),(R Z6713 u4 4),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2719,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z5268 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R Z6744 u4 4),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2771 u125 125)⟩,⟨⟨Z290,(R (R (R Z4277 u26 26) u90 90) u107 107),Z290,Z290⟩,⟨(R u71 Z1165 71),(R (R Z5394 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R (R Z6847 u4 4) u28 28),Z2196,Z2196⟩,(R u57 Z2940 57)⟩,⟨⟨Z462,Z4711,Z462,Z462⟩,⟨(R u93 Z1484 93),(R (R Z5674 u100 100) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2437,Z7458,Z2437,Z2437⟩,Z3373⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z6018 u4 4),Z1712,Z1712⟩,Z2634,Z3668⟩⟩,⟨⟨⟨Z35,(R Z4010 u76 76),Z35,Z35⟩,⟨Z974,(R (R Z5321 u26 26) u90 90),Z974,Z974⟩,⟨(R u71 Z2021 71),(R Z6774 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2836⟩,⟨⟨(R u71 Z325 71),(R (R Z4304 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1205,(R (R (R Z5410 u26 26) u90 90) u124 124),Z1205,Z1205⟩,⟨Z2249,(R Z6869 u4 4),Z2249,Z2249⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z514,(R (R (R Z4792 u26 26) u76 76) u90 90),Z514,Z514⟩,⟨(R Z1575 u29 29),(R Z5755 u107 107),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨(R Z2479 u64 64),(R Z7592 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3427⟩,⟨⟨Z770,(R Z5119 u84 84),Z770,Z770⟩,⟨Z1773,Z6366,Z1773,Z1773⟩,Z2666,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4123 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5351 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u102 Z2070 102),(R Z6804 u4 4),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2865⟩,⟨⟨(R u71 Z361 71),(R Z4362 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),(R Z5474 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),Z6957,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z621,(R (R Z4869 u76 76) u107 107),Z621,Z621⟩,⟨Z1597,(R Z5806 u107 107),Z1597,Z1597⟩,⟨(R u121 Z2535 121),(R Z7750 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3505⟩,⟨⟨(R Z806 u76 76),(R Z5172 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1835,(R Z6534 u28 28),Z1835,Z1835⟩,Z2682,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4207 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5378 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6826 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2905⟩,⟨⟨(R u1 Z401 1),(R Z4611 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R Z5592 u100 100),Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u125 125),Z7175,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5866 u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2598,Z7809,Z2598,Z2598⟩,Z3611⟩,⟨⟨(R u65 Z849 65),(R (R Z5200 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1951 102),(R Z6726 u4 4),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z2740 u54 54) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5286,Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z6750 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2807 126)⟩,⟨⟨Z294,(R (R Z4283 u26 26) u90 90),Z294,Z294⟩,⟨(R u71 Z1172 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2208,(R Z6856 u4 4),Z2208,Z2208⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5686 u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z7466,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3380⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u38 38),Z6070,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2646,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z5325 u26 26) u90 90) u124 124),Z1023,Z1023⟩,⟨Z2035,(R Z6786 u4 4),Z2035,Z2035⟩,Z2852⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4308 u26 26) u90 90) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R (R Z5414 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2253,(R Z6874 u4 4),Z2253,Z2253⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4796 u26 26) u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1581 93),(R Z5772 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2489,(R Z7596 u28 28),Z2489,Z2489⟩,Z3443⟩,⟨⟨Z779,(R (R (R Z5129 u84 84) u100 100) u107 107),Z779,Z779⟩,⟨(R (R Z1815 u100 100) u107 107),Z6390,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2670,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1082,Z1082⟩,⟨(R Z2081 u100 100),(R Z6810 u4 4),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2872⟩,⟨⟨(R u71 Z365 71),Z4445,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z5479 u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,(R Z6997 u28 28),Z2306,Z2306⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z632,(R (R (R Z4874 u76 76) u107 107) u124 124),Z632,Z632⟩,⟨(R u30 Z1608 30),Z5818,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2544 121),(R Z7757 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3522⟩,⟨⟨(R Z810 u76 76),(R Z5180 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1885,Z6614,Z1885,Z1885⟩,Z2686,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4238,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6833 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2911⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5610,Z1384,Z1384⟩,⟨Z2403,(R Z7249 u28 28),Z2403,Z2403⟩,Z3317⟩,⟨⟨Z689,(R (R Z4947 u26 26) u90 90),Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5962 u4 4),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,Z7815,Z2607,Z2607⟩,Z3619⟩,⟨⟨Z864,(R (R Z5204 u26 26) u90 90),Z864,Z864⟩,⟨(R u102 Z1957 102),(R Z6730 u4 4),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2745 u61 61),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z888 u26 26),(R Z5235 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1969 102),(R Z6737 u4 4),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2757⟩,⟨⟨(R Z270 u38 38),(R (R Z4262 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R (R Z6839 u4 4) u28 28),Z2171,Z2171⟩,Z2923⟩,⟨⟨(R u65 Z428 65),Z4662,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5640,Z1392,Z1392⟩,⟨Z2417,(R Z7322 u28 28),Z2417,Z2417⟩,Z3327⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4953,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5986 u4 4),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z7844,Z2619,Z2619⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3939 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5307,Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z6757 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4292 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,(R (R Z5403 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2242,(R Z6861 u4 4),Z2242,Z2242⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4776 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5697 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,(R Z7529 u28 28),Z2454,Z2454⟩,Z3388⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),Z6158,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2657,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R Z5344 u26 26) u90 90),Z1056,Z1056⟩,⟨(R Z2052 u38 38),(R Z6793 u4 4),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z2857⟩,⟨⟨Z334,(R Z4335 u107 107),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5448 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2258,(R Z6879 u4 4),Z2258,Z2258⟩,(R u57 Z3032 57)⟩,⟨⟨Z550,(R (R Z4842 u76 76) u100 100),Z550,Z550⟩,⟨Z1588,(R Z5788 u124 124),Z1588,Z1588⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7650 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3471⟩,⟨⟨Z788,(R (R Z5137 u84 84) u100 100),Z788,Z788⟩,⟨Z1821,Z6442,Z1821,Z1821⟩,Z2675,Z3762⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4170 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1103,(R (R (R (R Z5361 u26 26) u90 90) u100 100) u124 124),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z6816 u4 4),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2877⟩,⟨⟨(R u71 Z370 71),Z4562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,Z5491,Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),Z7079,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z652,(R (R Z4909 u84 84) u100 100),Z652,Z652⟩,⟨Z1637,Z5840,Z1637,Z1637⟩,⟨Z2560,(R Z7765 u28 28),Z2560,Z2560⟩,Z3551⟩,⟨⟨(R u1 Z825 1),(R (R Z5190 u84 84) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1899 102),Z6690,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5249 u100 100) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6741 u4 4),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R Z2767 u125 125)⟩,⟨⟨Z287,(R (R (R Z4267 u26 26) u90 90) u100 100),Z287,Z287⟩,⟨(R u71 Z1158 71),(R (R Z5391 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),(R (R Z6844 u4 4) u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z2929 u128 128)⟩,⟨⟨Z447,(R Z4686 u124 124),Z447,Z447⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5670 u100 100) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2430,(R Z7449 u28 28),Z2430,Z2430⟩,Z3339⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z6002 u4 4),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2629,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6762 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2827⟩,⟨⟨(R u71 Z321 71),(R (R Z4299 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1200,(R (R Z5407 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2246,(R Z6866 u4 4),Z2246,Z2246⟩,(R u121 Z2963 121)⟩,⟨⟨Z500,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z500,Z500⟩,⟨Z1560,(R (R Z5707 u100 100) u124 124),Z1560,Z1560⟩,⟨Z2472,(R Z7589 u28 28),Z2472,Z2472⟩,Z3417⟩,⟨⟨Z754,(R (R Z5090 u84 84) u100 100),Z754,Z754⟩,⟨Z1767,Z6334,Z1767,Z1767⟩,Z2663,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4059 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),(R (R Z5348 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z2058 102),(R Z6799 u4 4),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2862⟩,⟨⟨(R u7 Z342 7),Z4350,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),(R (R Z5452 u100 100) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2262,Z6897,Z2262,Z2262⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4859 u76 76) u107 107),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u93 Z1592 93),(R Z5797 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2515 57),(R Z7737 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3500⟩,⟨⟨Z800,(R (R (R Z5163 u84 84) u107 107) u124 124),Z800,Z800⟩,⟨Z1829,Z6486,Z1829,Z1829⟩,Z2679,Z3778⟩⟩,⟨⟨⟨Z194,(R (R Z4190 u26 26) u90 90),Z194,Z194⟩,⟨Z1121,(R (R Z5375 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z6822 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4599 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1363 u28 28),(R Z5506 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z7135 u28 28),Z2339,Z2339⟩,Z3256⟩,⟨⟨Z657,(R (R Z4939 u26 26) u90 90),Z657,Z657⟩,⟨(R Z1653 u94 94),Z5854,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7799,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3579⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),(R Z6718 u4 4),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2731,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5269,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6745 u4 4),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1167 71),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z6849 u4 4),Z2198,Z2198⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z465 u26 26),(R Z4722 u124 124),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u93 Z1485 93),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2441,Z7463,Z2441,Z2441⟩,Z3375⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R Z6022 u4 4),Z1720,Z1720⟩,Z2635,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4014 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R (R Z5322 u26 26) u90 90),Z977,Z977⟩,⟨(R u71 Z2022 71),(R Z6775 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2848⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4305 u26 26) u90 90) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1206,(R (R Z5411 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2250,(R Z6870 u4 4),Z2250,Z2250⟩,Z3018⟩,⟨⟨Z515,(R (R (R Z4793 u26 26) u76 76) u90 90),Z515,Z515⟩,⟨(R Z1577 u29 29),(R Z5758 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7593 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3434⟩,⟨⟨Z771,(R Z5120 u84 84),Z771,Z771⟩,⟨Z1791,Z6370,Z1791,Z1791⟩,Z2667,Z3737⟩⟩,⟨⟨⟨Z88,(R Z4124 u84 84),Z88,Z88⟩,⟨(R u30 Z1078 30),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u102 Z2071 102),(R Z6806 u4 4),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2866⟩,⟨⟨(R u71 Z362 71),Z4367,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1251 57),(R Z5475 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R Z6961 u28 28),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z625 u29 29),(R (R Z4870 u76 76) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1598,(R Z5808 u107 107),Z1598,Z1598⟩,⟨(R u121 Z2538 121),(R Z7751 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3512⟩,⟨⟨(R Z807 u76 76),(R Z5173 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1840 u4 4),(R Z6554 u28 28),(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z2683,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5379 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u107 107),(R Z6827 u4 4),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z2907⟩,⟨⟨(R u1 Z402 1),(R Z4612 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1374,(R (R Z5596 u100 100) u124 124),Z1374,Z1374⟩,⟨(R (R Z2346 u110 110) u125 125),Z7189,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z679,(R (R Z4944 u26 26) u90 90),Z679,Z679⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5872 u124 124),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2599,Z7810,Z2599,Z2599⟩,Z3612⟩,⟨⟨(R u65 Z854 65),(R (R Z5201 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1953 102),(R Z6727 u4 4),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R (R Z2741 u54 54) u61 61),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,Z5289,Z928,Z928⟩,⟨(R u7 Z1993 7),(R Z6751 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z4286 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R Z5399 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,(R Z6857 u4 4),Z2209,Z2209⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5687 u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R Z7491 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3382⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u38 38),Z6094,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2647,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),(R (R Z5326 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2036,(R Z6788 u4 4),Z2036,Z2036⟩,Z2853⟩,⟨⟨(R u71 Z330 71),(R (R Z4310 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R (R Z5415 u26 26) u90 90) u124 124),Z1222,Z1222⟩,⟨Z2254,(R Z6875 u4 4),Z2254,Z2254⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1582 93),Z5775,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2498,Z7613,Z2498,Z2498⟩,Z3446⟩,⟨⟨Z780,(R (R Z5131 u84 84) u100 100),Z780,Z780⟩,⟨(R (R Z1816 u100 100) u107 107),Z6394,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2671,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2083,(R Z6811 u4 4),Z2083,Z2083⟩,Z2873⟩,⟨⟨(R u71 Z366 71),(R (R Z4478 u100 100) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5481,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z6999 u28 28),Z2310,Z2310⟩,Z3211⟩,⟨⟨(R u93 Z635 93),(R Z4883 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u30 Z1609 30),Z5827,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2547 121),(R Z7759 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3524⟩,⟨⟨Z811,(R (R Z5181 u84 84) u124 124),Z811,Z811⟩,⟨Z1888,Z6622,Z1888,Z1888⟩,Z2693,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4239,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6834 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z2914⟩,⟨⟨(R u65 Z421 65),Z4649,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5615 u124 124),Z1388,Z1388⟩,⟨Z2404,(R Z7253 u28 28),Z2404,Z2404⟩,Z3319⟩,⟨⟨(R Z699 u94 94),(R (R Z4948 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5970 u4 4),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,Z7823,Z2608,Z2608⟩,Z3620⟩,⟨⟨Z868,(R (R Z5205 u26 26) u90 90),Z868,Z868⟩,⟨(R u102 Z1960 102),(R Z6731 u4 4),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2746,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25034 ok25034)
