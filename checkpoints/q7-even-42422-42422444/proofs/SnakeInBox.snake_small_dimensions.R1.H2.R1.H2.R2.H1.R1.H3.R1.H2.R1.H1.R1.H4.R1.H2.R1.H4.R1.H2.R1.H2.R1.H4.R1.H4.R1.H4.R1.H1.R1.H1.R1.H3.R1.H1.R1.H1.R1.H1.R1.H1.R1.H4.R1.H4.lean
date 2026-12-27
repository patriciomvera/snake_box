import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053928084040663068) (lf 7674638256163890004000) (lf 57349)) (node (lf 2886000675) (lf 1080976072835465292) (lf 972885278631592004) (lf 2886000675)) (node (lf 927851487757353094) (lf 1144050660901109872) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 7305703363693911605260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 1008916276754251848) (lf 7969849213937586257956) (lf 614411)) (node (lf 102815948431523) (lf 9371954898024021098554) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 630578721601978376) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 7453223277486374420500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 1116987276057215004) (lf 891813892698193962) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 1144024264971305032) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 8191093033839028895752) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 6493992586751244533782) (lf 3244303) (lf 3244303))) (node (node (lf 8043618171440365453450) (lf 9371783753541599313964) (lf 1071961177267748926) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 136354878619750) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 936823496263729160) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178833) (lf 6125039693076896153626) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335431) (lf 105565196386315) (lf 7674701306558673305632) (lf 1335431)) (node (lf 15369281699) (lf 131953475846230) (lf 8191291228506517274698) (lf 15369281699)) (node (lf 48933703852101) (lf 114359276273686) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 7305793435686459179020) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 139652204912766) (lf 972867686445547556) (lf 95118293049477)) (node (lf 26941055082509) (lf 1026932878112030784) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 5682272789415183171592) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 972878684514615316) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 8855301932278463594524) (lf 8191246174918057443370) (lf 117108525670547)) (node (lf 101167217918100) (lf 1117024662405906504) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232775720983) (lf 7453250292487068925960) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326245) (lf 7305676347593705472022) (lf 3326245) (lf 3326245))) (node (node (lf 10805813397) (lf 9371927868729675431980) (lf 111063023288394) (lf 10805813397)) (node (lf 5033746499) (lf 136354475016278) (lf 5033746499) (lf 5033746499)) (node (lf 1144036915530023070) (lf 5682272791614206427148) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3318163) (lf 828755800259641370) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 16644472967) (lf 7969903254934091546656) (lf 4630618117)) (node (lf 15503515811) (lf 126459139489894) (lf 15503515811) (lf 15503515811)) (node (lf 119311039013061) (lf 111062083518506) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826572574827) (lf 6124994653782087483412) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 136354072715354) (lf 101166210678822) (lf 1695889)) (node (lf 4228243499) (lf 1117015865775882304) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 6125012661583527231496) (lf 62127843434573) (lf 62127843434573)) (node (lf 210015244501054) (lf 7674755343157132083220) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 86871553228934) (lf 136349911531548) (lf 7453340386469849055280) (lf 86871553228934)) (node (lf 172627285327898) (lf 136354744336460) (lf 172627285327898) (lf 172627285327898)) (node (lf 1117015867454554312) (lf 972878683709308936) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359031) (lf 999900282413105174) (lf 3359031) (lf 3359031))) (node (node (lf 10805829783) (lf 1035930180957028410) (lf 8191237178713918963774) (lf 10805829783)) (node (lf 112713432342723) (lf 8855446081551400173658) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 7305604284502109274124) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359083) (lf 882790196339834906) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 116561118552128) (lf 828755800930730020) (lf 581639)) (node (lf 101166211170440) (lf 864793388808405050) (lf 101166211170440) (lf 101166211170440)) (node (lf 129206375243971) (lf 5460866824533992112136) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485287) (lf 7453178241490100633620) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731785) (lf 139653278687358) (lf 909818391173873702) (lf 2214731785)) (node (lf 62126769446957) (lf 1117004871196311624) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 7010483398720960593928) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 7969687076654419230742) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 9371981903129110954012) (lf 8781560002974881234992) (lf 1269787)) (node (lf 8523341883) (lf 125358957035610) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522881) (lf 7969885235038023893014) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919820304) (lf 918844287226576968) (lf 8191327250706466537534) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 1117021365481586784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 7305649320498383061004) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359103) (lf 7305658338692754096160) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 98967590363180) (lf 8781442900588476366880) (lf 286731)) (node (lf 15235063971) (lf 123159530864736) (lf 8191264204709729747014) (lf 15235063971)) (node (lf 1035941177349128326) (lf 81373255860236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846534) (lf 882806691430170636) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1663115) (lf 981896878281670732) (lf 7674728330355460833316) (lf 1663115)) (node (lf 129204361715875) (lf 1117019163908161594) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 6124985639985762959368) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792661942320) (lf 8191102047635353419796) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10134659219) (lf 116560313417756) (lf 999900283755282474) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 9371927884122838220872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 981901281160872082) (lf 7010510420318724866056) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3424537) (lf 6494001593950499291158) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236557) (lf 8265042159511796252716) (lf 972885284000301124) (lf 18143888236557)) (node (lf 106115691389105) (lf 1144042962440667242) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451415) (lf 999873891047030792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359063) (lf 7010483408616565243930) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 14228553739) (lf 7305793446681575456800) (lf 1597579)) (node (lf 11611185285) (lf 125358956773466) (lf 8781650089261079969866) (lf 11611185285)) (node (lf 48933166948361) (lf 96767761055776) (lf 48933166948361) (lf 48933166948361)) (node (lf 199018785882154) (lf 7674737324360576057356) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 7527046280383705464964) (lf 15301959766) (lf 7305676356389798494246) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1144030866470584384) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 6493929528659879837704) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 7674701299961603538964) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283269) (lf 8265042150715703230492) (lf 7969903260431649685546) (lf 117110136283269)) (node (lf 170428463366166) (lf 1008922878454530124) (lf 170428463366166) (lf 170428463366166)) (node (lf 1540282755513507862) (lf 7010555456314998652936) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3309863) (lf 7010555464011580047382) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 9371954890327439704108) (lf 114361558171728) (lf 1302559)) (node (lf 15235326147) (lf 16644866134) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 6493929530858903093260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473761) (lf 8191147086930162090010) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 139650057461886) (lf 8191291205416773091360) (lf 10000343173)) (node (lf 12416508069) (lf 139653279023230) (lf 12416508069) (lf 12416508069)) (node (lf 972891882211819716) (lf 13557497930) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826572574799) (lf 7453160227091591118868) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302663) (lf 1035951068926492768) (lf 7969849215037097885734) (lf 1302663)) (node (lf 11879702699) (lf 1080989267780304960) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 7231817306008113594376) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310257855) (lf 8781559987581718446100) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675913) (lf 9371927859933582409756) (lf 7674728336952530599984) (lf 1543675913)) (node (lf 102816351084699) (lf 9371999943915899535436) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354476007624) (lf 7231979435594699227144) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391803) (lf 7453340372176197894166) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 1144016572014116922) (lf 7674737351848366751806) (lf 12819095707)) (node (lf 125907840311491) (lf 1144039664308437082) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 6272613637970259607564) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539307) (lf 909811794104107034) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 1035933476740448320) (lf 7674611236765148987428) (lf 1630343)) (node (lf 32438747504683) (lf 7527172404258653405242) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 6051162634893771505672) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 828750302298767380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436088337) (lf 136354878021734) (lf 972868785957175334) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 1008922878186094664) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178579089) (lf 7674566185375712411656) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 1117024659453116444) (lf 8191327243009885143088) (lf 85232590957989897477251082)) (node (lf 140200686117051) (lf 136354073313370) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794261) (lf 7674737322161552801800) (lf 1794261) (lf 1794261)) (node (lf 3162439) (lf 7674755344256643710998) (lf 3162439) (lf 3162439))) (node (node (lf 106113677893777) (lf 1008916279774150728) (lf 8781650082664010203198) (lf 106113677893777)) (node (lf 1630279) (lf 1144050659827368032) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 8781388846397831544844) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473791) (lf 8191102054232423186464) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116559776407596) (lf 909828290536620064) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 131955623886960) (lf 8191291226307494019142) (lf 12013887651)) (node (lf 57729259987013) (lf 111060070252556) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 972878683977744396) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42333143932933) (lf 136353133191244) (lf 891802893152731172) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 1144050657277231162) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 7231790284410349322248) (lf 13758931085) (lf 13758931085)) (node (lf 132507124760752) (lf 828759098391920660) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403111059) (lf 136351522717724) (lf 7453340383171314171946) (lf 10403111059)) (node (lf 12550824099) (lf 9371954905720602493000) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 7674593206973476683784) (lf 14295916693) (lf 14295916693)) (node (lf 3293467) (lf 7305658333195195957270) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635340) (lf 8855355984270085161004) (lf 936857586492899398) (lf 1279039888305635340)) (node (lf 106115624272048) (lf 125358956036182) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862815) (lf 6272559594774731063308) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359067) (lf 7674566195271317061658) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 12080734294) (lf 882793494874718240) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 136354073051226) (lf 8781623070961850581072) (lf 15369281669)) (node (lf 57729796874249) (lf 114359947362336) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 7969903243938975268876) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 16644137046) (lf 7010555472807673069606) (lf 385041)) (node (lf 95119165653132) (lf 1026940574693539904) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 16712122552) (lf 7674728321559367811092) (lf 16712122552) (lf 16712122552))) (node (node (lf 954862087049461892) (lf 9371846795140289593372) (lf 8191327239711350259754) (lf 954862087049461892)) (node (lf 136902151184565) (lf 125358016479308) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 7674638242969750470664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 792716004769005590) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1117021361991925804) (lf 1071975470918910040) (lf 6375612447)) (node (lf 14161633475) (lf 1080992560946430038) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 7674521151578461880332) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359079) (lf 972878684917268506) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 981886982677020730) (lf 972865487422292000) (lf 11074117765)) (node (lf 12416508041) (lf 1080992565509881962) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211803272) (lf 130854635290686) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140203907735787) (lf 675621314945531924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695903) (lf 136354475368544) (lf 7453367402570055188518) (lf 1695903)) (node (lf 11745452199) (lf 9371981922920320254016) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 7969687068957837836296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204243140798) (lf 8781587009179482718228) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5972877321) (lf 1117015863359963164) (lf 7674737344151785357360) (lf 5972877321)) (node (lf 102816283967642) (lf 119860995244118) (lf 102816283967642) (lf 102816283967642)) (node (lf 190221820584010) (lf 7969849198544423469064) (lf 190221820584010) (lf 190221820584010)) (node (lf 3211583) (lf 8781505945485701529622) (lf 3211583) (lf 3211583))) (node (node (lf 14966841503) (lf 981890283963367488) (lf 8781541996272953114686) (lf 14966841503)) (node (lf 125908377215173) (lf 9372026973210245202010) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (node (lf 3408241) (lf 7305649331493499338784) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9731907717) (lf 136352327884864) (lf 7010555471708161441828) (lf 9731907717)) (node (lf 58827831894059) (lf 9371846811632964010042) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478226456714) (lf 828739306377019400) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372026984762366017710) (lf 7453205263087864905748) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456909) (lf 1144042957541720170) (lf 828759099868315690) (lf 11879456909)) (node (lf 16174686383) (lf 136353670561864) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 8781370829800298774536) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 7305631311597431685142) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 116560313548844) (lf 8781650074967428808752) (lf 120409073885339)) (node (lf 140200551866527) (lf 1144037464882528352) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843405) (lf 8781541966586139164680) (lf 1843405) (lf 1843405)) (node (lf 3293511) (lf 8781559988681230073878) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821505680) (lf 1080973873812209736) (lf 8191246189211708604484) (lf 1008894837821505680)) (node (lf 98530627489893313900199942) (lf 136355549839472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 7010528436916257636364) (lf 61029942616103) (lf 61029942616103)) (node (lf 16644104203) (lf 7231889376796291186720) (lf 16644104203) (lf 16644104203))))) (node (node (node (node (lf 1335429) (lf 136350985674796) (lf 101165808025632) (lf 1335429)) (node (lf 1315075282931302404) (lf 123157382692950) (lf 8781623065464292442182) (lf 1315075282931302404)) (node (lf 44535120453641) (lf 91269531746326) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621357445551800392) (lf 7453340366678639755276) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 81000834017446539126980612) (lf 126458065379430) (lf 909817291662245924) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8265042170506912530496) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7969660047360073564168) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 882806691967041556) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 7379562406379015110684) (lf 7305793452179133595690) (lf 14161240211)) (node (lf 101716973740181) (lf 9371981927318366765128) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 6494019600652427411464) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178785) (lf 747680008495218710) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 125355868995628) (lf 1071965575314260038) (lf 86322065875085)) (node (lf 106115221553312) (lf 1144034160575987798) (lf 106115221553312) (lf 106115221553312)) (node (lf 1008928926708908190) (lf 7305577262904345001996) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490139) (lf 7453223280784909303834) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 15302295691) (lf 8191246169420499304480) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1053965470187470944) (lf 8781650096957661364312) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 111061680865316) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207784521898) (lf 8191327223218675843084) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 1035947770391609434) (lf 891813892429758502) (lf 1187979)) (node (lf 3288719399) (lf 9371927879724791709760) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8191029983444245594120) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 7674737328758622568468) (lf 2089087) (lf 2089087))) (node (node (lf 188435) (lf 9371864809538799108124) (lf 936849889374634032) (lf 188435)) (node (lf 1531963) (lf 1117012568046256204) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 882806691161735176) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178801) (lf 891813891356016662) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 900822192135667770) (lf 7305793463174249873470) (lf 4228112407)) (node (lf 42336097181763) (lf 1144046255204073558) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321425) (lf 6272586616372495335436) (lf 15101321425) (lf 15101321425)) (node (lf 3211625) (lf 7453340374375221149722) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 1053944576715079738) (lf 7010510435711887654948) (lf 13221798021)) (node (lf 12416589961) (lf 1144046258828066928) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 118761215164496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 828747003763834900) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 131956697260144) (lf 891803992664358950) (lf 1140957193)) (node (lf 16040452263) (lf 954875284610973768) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595533) (lf 6125039683181291503624) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195139) (lf 6272586621870053474326) (lf 3195139) (lf 3195139))) (node (node (lf 5972959241) (lf 136354743943196) (lf 7674755358550294872112) (lf 5972959241)) (node (lf 69823350956091) (lf 131955623329878) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070923) (lf 7305793433487435923464) (lf 14967070923) (lf 14967070923)) (node (lf 3408193) (lf 8191237156723686408214) (lf 3408193) (lf 3408193))) (node (node (lf 6509830173) (lf 1053947878001426496) (lf 909831585313407038) (lf 6509830173)) (node (lf 125907840311429) (lf 1144039664711090272) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 8191075021639542636556) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 6494001599448057430048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 116561655423048) (lf 792723701350400036) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 1144030866067931194) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 7453115184498247565320) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372022478413690945710) (lf 720657311219318804) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940553) (lf 139654620864638) (lf 7969786166841337839658) (lf 14026940553)) (node (lf 16174686381) (lf 125357748043848) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 7010501413119470108680) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260685) (lf 8191075027137100775446) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 1035926881885274156) (lf 936853188446388286) (lf 120409073868947)) (node (lf 9371810785588751483038) (lf 16644866260) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1679517) (lf 909801898499457032) (lf 1679517) (lf 1679517)) (node (lf 3342667) (lf 8191327228716233981974) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880453062800) (lf 1008918478797406284) (lf 7969930296323065118788) (lf 1008911880453062800)) (node (lf 113812943986883) (lf 1117024664419172454) (lf 113812943986883) (lf 113812943986883)) (node (lf 1612349146718330918) (lf 8191120057635816423436) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 85771235803164) (lf 828759099197227040) (lf 85771235803164) (lf 85771235803164)))))) (node (node (node (node (node (lf 155653) (lf 136349911932956) (lf 7969786161343779700768) (lf 155653)) (node (lf 11208532131) (lf 136353133527116) (lf 999906876395864132) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 91268592222216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 7453277316283856453644) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 1035937874518523976) (lf 8191210142822503530532) (lf 1155211)) (node (lf 129204227498147) (lf 136354744188986) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 5534689829625983565832) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 7674584206371291693076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 864790094971142172) (lf 909828291207708714) (lf 1204243)) (node (lf 16174817457) (lf 8265123239698251857992) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 6272640657369000624136) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 7453223278585886048278) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 8265006130714777223212) (lf 891820490707484740) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 1144040763417411686) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 8191327221019652587528) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211601) (lf 6272613645666841002010) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597575) (lf 105565197000768) (lf 7969849211738563002400) (lf 1597575)) (node (lf 125905692565667) (lf 16644472918) (lf 936859780147445834) (lf 125905692565667)) (node (lf 57729796874309) (lf 118757322850326) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 7453367388276404027404) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 119856096297046) (lf 6494019617145101828134) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 1117004870659440704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 5903633718300100444168) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 101165002719252) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117110136283283) (lf 1116998271173656604) (lf 891806191687614506) (lf 117110136283283)) (node (lf 99517749035156) (lf 9372026963314640552008) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106488855) (lf 7674611221371986198536) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 7453250300183650320406) (lf 3162407) (lf 3162407))) (node (node (lf 10805813389) (lf 1026943871886295084) (lf 1071967774337515594) (lf 10805813389)) (node (lf 13356277955) (lf 1144037459110920278) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 5903633720499123699724) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 7453250302382673575962) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 16644472843) (lf 8191264183819008819232) (lf 2483200005)) (node (lf 15503581351) (lf 128658162745450) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 104465416306736) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574823) (lf 828744804740546580) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302667) (lf 1144034161448697946) (lf 1071957877524906022) (lf 1302667)) (node (lf 4228243495) (lf 9371954901322555981888) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 6272586614173472079880) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884026638398) (lf 7969903248337021779988) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10134634630) (lf 1144000075715493916) (lf 7969849220534656024624) (lf 10134634630)) (node (lf 105015911276715) (lf 1144039663368912972) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159866671304) (lf 999900281473581064) (lf 123159866671304) (lf 123159866671304)) (node (lf 3408183) (lf 101165136936982) (lf 3408183) (lf 3408183))) (node (node (lf 12819112095) (lf 1053944579466543162) (lf 882809987549134910) (lf 12819112095)) (node (lf 117111478853827) (lf 1117015867520712794) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101272273) (lf 7453178237092054122508) (lf 15101272273) (lf 15101272273)) (node (lf 3391851) (lf 7453376403172240179226) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 105562176667712) (lf 7010528450110397169700) (lf 1122439)) (node (lf 101166882275464) (lf 1026926280639512634) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314784459) (lf 5534653800828964536328) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994831) (lf 693635713455046676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 1053968765970890854) (lf 8781559997477323096102) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 9371864833728054919240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178579145) (lf 7231844327605877866504) (lf 132505178579145) (lf 132505178579145)) (node (lf 3482023) (lf 8191048005539336503318) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 8855491083462813499420) (lf 7969930285327948841008) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1035947775290556506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245001371) (lf 882780300735184904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 116561655791688) (lf 972881980096708670) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 9371999954911015813216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369781444) (lf 7453223273088327909388) (lf 15369781444) (lf 15369781444)) (node (lf 3383707) (lf 7453232291282698944544) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 837764098019508268) (lf 855785095008075808) (lf 548875)) (node (lf 11476983971) (lf 15302557876) (lf 909835983359918150) (lf 11476983971)) (node (lf 1646665) (lf 87970325725196) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 891813890684928012) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 125358016913484) (lf 882795693897973796) (lf 1155085)) (node (lf 129205167055019) (lf 9371981919621785370682) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432133) (lf 6272559592575707807752) (lf 14027432133) (lf 14027432133)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 981883685282988060) (lf 101166479114282) (lf 10403094675)) (node (lf 12550840499) (lf 1026943873765343304) (lf 12550840499) (lf 12550840499)) (node (lf 14564368595) (lf 7231871349203642138632) (lf 14564368595) (lf 14564368595)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1117002670293975084) (lf 107764488405060) (lf 15944730714125)) (node (lf 106115691389089) (lf 136355549708400) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364451407) (lf 1071931485487693832) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408215) (lf 7231844337501482516506) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 14228553867) (lf 7453367399271520305184) (lf 1335443)) (node (lf 15369347237) (lf 1035947773143072858) (lf 1071967769371410506) (lf 15369347237)) (node (lf 57729259970569) (lf 12349341728) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 8191246158425383026700) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980976582794) (lf 126452897726550) (lf 7453250308979743342630) (lf 7527046286980976582794)) (node (lf 96768634470564) (lf 981890277923536960) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448519) (lf 828744803935240200) (lf 14027448519) (lf 14027448519)) (node (lf 139654621749478) (lf 7969849205141493235732) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 810733704834072708) (lf 1026930676672823324) (lf 8191264189316566958122) (lf 810733704834072708)) (node (lf 20804255782) (lf 136353670594636) (lf 20804255782) (lf 20804255782)) (node (lf 1540279456911376406) (lf 7231916385199915925512) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3326247) (lf 7305703369191469744150) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 136354744074284) (lf 1071971072872398928) (lf 2214846491)) (node (lf 13624729795) (lf 139653278580822) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 828744804203675660) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 891813891624452122) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 864793392365174842) (lf 936836690403262496) (lf 11074084997)) (node (lf 11208532105) (lf 1080990366486626406) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 13960151120) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324327) (lf 7674521155976508391444) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 1080987065200279648) (lf 8191210143922015158310) (lf 1433735)) (node (lf 11879702695) (lf 136354744238144) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 7305604282303086018568) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773386943) (lf 7969930269934786052116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972877333) (lf 1026943870812553244) (lf 8191237171017337569328) (lf 5972877333)) (node (lf 104466155454634) (lf 1117024662674341964) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117015867454554312) (lf 7305766411889671651336) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440955) (lf 7969849206241004863510) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 900825490670551104) (lf 7969885257028256448574) (lf 14966579355)) (node (lf 125908377182403) (lf 9371981937213971415130) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976446263456) (lf 828750301761896460) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3285391) (lf 936833391868379162) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 1053947875249963072) (lf 7969759141945038684196) (lf 1122313)) (node (lf 32438613270563) (lf 1026930678686089274) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314768067) (lf 6124949611188743929864) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 7010483405318030360596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219409) (lf 1144040758518464614) (lf 8781623047872106397734) (lf 5436219409)) (node (lf 11879702701) (lf 125358554284104) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353737) (lf 7969714090555602108424) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211529) (lf 828750302432985110) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 1144050655263965212) (lf 972874283515314224) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 1144034166347645018) (lf 140200686117039) (lf 140200686117039)) (node (lf 1794253) (lf 7969885227341442498568) (lf 1794253) (lf 1794253)) (node (lf 3211591) (lf 7969903249436533407766) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454621) (lf 125357748813896) (lf 1071961172301643838) (lf 123708011454621)) (node (lf 43435608825923) (lf 136354878750822) (lf 43435608825923) (lf 43435608825923)) (node (lf 15369535652) (lf 7010510422517748121612) (lf 15369535652) (lf 15369535652)) (node (lf 3506559) (lf 747685506053357600) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 936849888300892192) (lf 1106053)) (node (lf 15235113123) (lf 16644735156) (lf 936857581124190278) (lf 15235113123)) (node (lf 40136939708425) (lf 114358605185036) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 999900281742016524) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 14228185174) (lf 7674755351953225105444) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 954873085050814528) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 7305577260705321746440) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 7453277320681902964756) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 7969849217236121141290) (lf 12013723795)) (node (lf 12550824083) (lf 136354744303688) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 7969741112153366380552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 7453232285785140805654) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397525) (lf 1117004869317263404) (lf 972886383511928902) (lf 88521223397525)) (node (lf 106115624272032) (lf 1035947767908483158) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612367) (lf 828743704692031500) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391835) (lf 7969714100451206758426) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 119858847760395) (lf 7453376406470775062560) (lf 1089541)) (node (lf 125906229502117) (lf 1144034164200161370) (lf 999913473465630800) (lf 125906229502117)) (node (lf 57730333745161) (lf 118757993938976) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857656139978) (lf 8191264172823892541452) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647185) (lf 139647305891926) (lf 7453277330577507614758) (lf 647185)) (node (lf 96768634421388) (lf 8486484164185122619456) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972619) (lf 7453160220494521352200) (lf 14966972619) (lf 14966972619)) (node (lf 136905708208312) (lf 7969876226739257507860) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7822230220957683957892) (lf 8265060165114212745244) (lf 855785096081817648) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 1035940071327055948) (lf 16711622837) (lf 16711622837)) (node (lf 6510288983) (lf 7969786148149640167432) (lf 6510288983) (lf 6510288983)) (node (lf 3260715) (lf 8781442895090918227990) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 1117024660526858284) (lf 122058139566174) (lf 2080595991)) (node (lf 15235375299) (lf 136355146186838) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738332016672) (lf 7969669056758351577100) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424615) (lf 999900282681540634) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 1008908580441292858) (lf 999887085186564128) (lf 13221601413)) (node (lf 12416589989) (lf 136355146793066) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 122059079008326) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 5903651739295679725588) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695919) (lf 1144037459983581280) (lf 8191237165519779430438) (lf 1695919)) (node (lf 12819226795) (lf 1117021363334103104) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 8191047997842755108872) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203706269886) (lf 972858890352525332) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214764553) (lf 9371954881531346681884) (lf 8191246178216592326704) (lf 2214764553)) (node (lf 855786745484361882) (lf 123159530176598) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 190221820583962) (lf 8191210127429340741640) (lf 190221820583962) (lf 190221820583962)) (node (lf 3277119) (lf 7305793441184017317910) (lf 3277119) (lf 3277119))) (node (node (lf 8191210140627843104918) (lf 1008911881727639616) (lf 7674755366246876266558) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 1144050659424714842) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 7453205258689818394636) (lf 15369789603) (lf 15369789603)) (node (lf 3457393) (lf 7453223284083444187168) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490004101) (lf 1144019867529101376) (lf 7305703376888051138596) (lf 13490004101)) (node (lf 58827831861283) (lf 1117004870256787514) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058123378647646346) (lf 7010393326728413020168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 7674566191972782178324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 136355549110384) (lf 7010555475006696325162) (lf 14026940557)) (node (lf 132504104607919) (lf 1144030867007455304) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906966728) (lf 6125057697579801018376) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178765) (lf 7453205264187376533526) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 981883686356729900) (lf 882809992917844030) (lf 102815008776339)) (node (lf 864796144299262110) (lf 126459139752038) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843357) (lf 7674755336560062316552) (lf 1843357) (lf 1843357)) (node (lf 3195211) (lf 7969930271034297679894) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453079196) (lf 136352865091656) (lf 891820485338775620) (lf 1008911880453079196)) (node (lf 98531217785703672605851654) (lf 1144046262049292400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7305676342096147333132) (lf 57731273252903) (lf 57731273252903)) (node (lf 774704907143184412) (lf 7305676353091263610912) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1597573) (lf 136350985707564) (lf 1071957877122252832) (lf 1597573)) (node (lf 1315075282931302404) (lf 15302295638) (lf 999907975907491910) (lf 1315075282931302404)) (node (lf 57730333745223) (lf 12349259798) (lf 57730333745223) (lf 57730333745223)) (node (lf 197919140266056) (lf 7969849200743446724620) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 81000834017453136398098442) (lf 131955623518320) (lf 8781559996377811468324) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1026930679088742464) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8191020976244990836744) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 864776896133988380) (lf 7453367404769078444074) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8855491107652069310536) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 7010528434717234380808) (lf 14295802005) (lf 14295802005)) (node (lf 3211553) (lf 6494019608349008805910) (lf 3211553) (lf 3211553))) (node (node (lf 10537361557) (lf 136350985273388) (lf 936859785516154954) (lf 10537361557)) (node (lf 1597507) (lf 125359358738518) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479582) (lf 7453151215494289850380) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211615) (lf 6494001596149522546714) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630585349) (lf 126455917895782) (lf 891800694129475616) (lf 4630585349)) (node (lf 1368103) (lf 1080987067951743072) (lf 1071975465952804952) (lf 1368103)) (node (lf 119311039013063) (lf 12349390886) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071985919098699946) (lf 972854492306014220) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 1053962168901124186) (lf 909828290939273254) (lf 1187975)) (node (lf 4228259887) (lf 1026943873228472384) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 675614717875765256) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 7969885233938512265236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 253975) (lf 136353670201372) (lf 972878686393663536) (lf 253975)) (node (lf 34638576050203) (lf 9371927886321861476428) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 891813890416492552) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 909828289865531414) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 981886985428484154) (lf 7453367415764194721854) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 139654620758102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321377) (lf 828747003226963980) (lf 15101321377) (lf 15101321377)) (node (lf 3228009) (lf 8191210137324945391642) (lf 3228009) (lf 3228009)))) (node (node (node (lf 73735) (lf 136351925231674) (lf 7305658340891777351716) (lf 73735)) (node (lf 828759099600830600) (lf 139654621200510) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 130855843250256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 7010456383720266088468) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731789) (lf 16644866183) (lf 7674755353052736733222) (lf 2214731789)) (node (lf 16040583343) (lf 918844280918343752) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 6272613635771236352008) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 828747003898052630) (lf 3227907) (lf 3227907))) (node (node (lf 1261056276323024916) (lf 8634112140179386712092) (lf 7969903263730184568880) (lf 1261056276323024916)) (node (lf 4362592303) (lf 16644735062) (lf 4362592303) (lf 4362592303)) (node (lf 14967070875) (lf 7453367386077380771848) (lf 14967070875) (lf 14967070875)) (node (lf 3440961) (lf 882787997316579350) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293661) (lf 1080969475765698624) (lf 7969930293024530235454) (lf 53330676293661)) (node (lf 125908377182341) (lf 8634112177562782056544) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 720652913172807692) (lf 15772442819) (lf 15772442819)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 109960223178824) (lf 909828290805055524) (lf 106507)) (node (lf 90068884532267569981440010) (lf 1144016568389910586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 7674476113383164837896) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 6272631656766815633428) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 7084324429206577840156) (lf 8191147095726255112234) (lf 11879587985)) (node (lf 106114751766673) (lf 1035937872303800392) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906933904) (lf 7305649318299359805448) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293453) (lf 720658410730946582) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 136351522848812) (lf 972881985465417790) (lf 6862900449933387776138)) (node (lf 1144019871287591070) (lf 139653279285374) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1008926177527169180) (lf 8781559980984648679432) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3375437) (lf 972859989864153110) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 125358017249356) (lf 8191291225207982391364) (lf 1335331)) (node (lf 127007083520195) (lf 1144050660230021222) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 765688909446594572) (lf 131407143526599) (lf 131407143526599)) (node (lf 1008892087498440732) (lf 7010555469509138186272) (lf 1008892087498440732) (lf 1008892087498440732)))))) (node (node (node (node (node (lf 286725) (lf 136349911965724) (lf 8191147090228696973344) (lf 286725)) (node (lf 11476967587) (lf 14228553814) (lf 7674755370644922777670) (lf 11476967587)) (node (lf 1035937878814244998) (lf 108860778528776) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 7969786150348663422988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 136352864723016) (lf 855774096133701668) (lf 1269899)) (node (lf 129205167038635) (lf 1144039662160953402) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432139) (lf 5682263782215928414216) (lf 14027432139) (lf 14027432139)) (node (lf 1657386792662138960) (lf 7453232284685629177876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812111379) (lf 900818891990171676) (lf 936849888971980842) (lf 1812111379)) (node (lf 16174686353) (lf 8486484168583169130568) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 7969732112650693017622) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1116998272247398444) (lf 909834889216999492) (lf 1286173)) (node (lf 175926223028256) (lf 1080992567657365610) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701911) (lf 972852293282758664) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244369) (lf 6493974574551758274586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 109963243479112) (lf 8191210140623480274976) (lf 1204363)) (node (lf 125906229436579) (lf 139650057355350) (lf 8781587038866296668234) (lf 125906229436579)) (node (lf 44535120437257) (lf 122055857782806) (lf 44535120437257) (lf 44535120437257)) (node (lf 199018987479114) (lf 7674728317161321299980) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 6346382602072256233604) (lf 123154362794070) (lf 828755801064947750) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 981901279884951616) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 6124994647185017716744) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 1071957876316946452) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626117) (lf 9371810766343270563868) (lf 8781541985277836836906) (lf 99516339626117)) (node (lf 101167217803412) (lf 1144050658216755272) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232641372183) (lf 7969759126551875895304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 8191120063133374562326) (lf 3211559) (lf 3211559))) (node (node (lf 10537312397) (lf 8855446056262632734764) (lf 972891881070067792) (lf 10537312397)) (node (lf 13624713411) (lf 128658162139222) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 6051207673089068548108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408225) (lf 7010555466210603302938) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 16644472971) (lf 909815092638990368) (lf 4630814725)) (node (lf 1035923583015338118) (lf 131956697628784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 111062486171696) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856897103) (lf 7010438369321756573716) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433739) (lf 125359359090784) (lf 7305766428382346068006) (lf 1433739)) (node (lf 7449468967) (lf 1035953271506518080) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 6493947543058389352456) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310388959) (lf 8191264177221939052564) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10604437638) (lf 8265123215508996046876) (lf 7305793455477668479024) (lf 10604437638)) (node (lf 105015911276699) (lf 8855473095452583051340) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354476007636) (lf 101164197412872) (lf 136354476007636) (lf 136354476007636)) (node (lf 3424567) (lf 1071957876451164182) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 1080966177230815290) (lf 8781532989073698357310) (lf 14966595743)) (node (lf 125907571876035) (lf 9371954915616207143002) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101272225) (lf 693631315408535564) (lf 15101272225) (lf 15101272225)) (node (lf 3441003) (lf 7674755346455666966554) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 125357211574336) (lf 7305676355290286866468) (lf 1237127)) (node (lf 101166882259080) (lf 8486367067296275890234) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416439491) (lf 5682227753418909384712) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994799) (lf 6125039689778361270292) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957257) (lf 1080990363735162982) (lf 8191291208715307974694) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 116561655021640) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724066449) (lf 7305631303900850290696) (lf 114912724066449) (lf 114912724066449)) (node (lf 3514795) (lf 6125039690877872898070) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 1117021360918183964) (lf 8191291214212866113584) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 1053962173800071258) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 8781532959386884407304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195205) (lf 891795196571336726) (lf 3195205) (lf 3195205))) (node (node (lf 123705863954589) (lf 109963243077704) (lf 8781623061066245931070) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 1117024664016519264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781412) (lf 7969732107153134878732) (lf 15369781412) (lf 15369781412)) (node (lf 3408255) (lf 7674593220167616217120) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 864785695783780396) (lf 882806692772347936) (lf 286739)) (node (lf 12013854883) (lf 126458065748070) (lf 8781560015069509140550) (lf 12013854883)) (node (lf 44535120453701) (lf 96766418878476) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 909828289194442764) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 24740957921293) (lf 1035940073810214988) (lf 7453376408669798318116) (lf 24740957921293)) (node (lf 129205167022243) (lf 1117021362931449914) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 828743704423596040) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175186128) (lf 7453250299084138692628) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013707411) (lf 1008905283047260188) (lf 1071957877793341482) (lf 12013707411)) (node (lf 12148170915) (lf 8855446071655795523656) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 7305658325498614562824) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244315) (lf 7010510428015306260502) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 8265060173910305767468) (lf 1071964475802632260) (lf 18143888187405)) (node (lf 106115691323553) (lf 1144046260975550576) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658223678075989245982) (lf 5534689831825006821388) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424599) (lf 7305631313796454940698) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 12080701526) (lf 7674728328156437577760) (lf 1597587)) (node (lf 12148056197) (lf 1053962171652587610) (lf 8191327260602071187536) (lf 12148056197)) (node (lf 57730333810761) (lf 104464342564896) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962027) (lf 891789699013197836) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980775231620) (lf 128652189450326) (lf 8191120071929467584550) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 136352327450688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 7010438362724686807048) (lf 14966989007) (lf 14966989007)) (node (lf 136905775325369) (lf 7305793440084505690132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 8855337961075482624028) (lf 909820590197129258) (lf 954848892909928580)) (node (lf 20804255766) (lf 1144030867275890764) (lf 20804255766) (lf 20804255766)) (node (lf 12617996333166656798742) (lf 7305703361494888349704) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3162411) (lf 7453277321781414592534) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 8855473077860397006892) (lf 999917876880851032) (lf 2214846487)) (node (lf 14161600707) (lf 1053968763756265558) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 7231799293808627335180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 909828290133966874) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 116560715931706) (lf 8781587015776552484896) (lf 13221568645)) (node (lf 12416589991) (lf 136354878357606) (lf 12416589991) (lf 12416589991)) (node (lf 972888033719779464) (lf 15973417070) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110621361578709332299202606) (lf 7969669061156398088212) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695879) (lf 136354475016199) (lf 855775195645329446) (lf 1695879)) (node (lf 12819243183) (lf 1144039662563606592) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487368) (lf 7453178234893030866952) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140204243271902) (lf 8191291198819703324692) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214780937) (lf 8486511165991677591580) (lf 882802290967740464) (lf 2214780937)) (node (lf 104466155454618) (lf 9372026965513663807564) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794139) (lf 7453340364479616499720) (lf 1794139) (lf 1794139)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 116561118920768) (lf 8191246185913173721150) (lf 12819095703)) (node (lf 117111747322053) (lf 9371999951612480929882) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 7010483400919983849484) (lf 15504023779) (lf 15504023779)) (node (lf 3309935) (lf 972862188887408666) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1140924421) (lf 1080969472745799744) (lf 765702103586127908) (lf 1140924421)) (node (lf 58827831877675) (lf 8855337977568157040698) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 6272523563778688778248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452463) (lf 7231844334202947633172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 1080992562758418538) (lf 999890383721447462) (lf 9731940489)) (node (lf 132503030849709) (lf 1035944475950366792) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085524113) (lf 8191075019440519381000) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227913) (lf 7010483406417541988374) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 900818893063913516) (lf 8781623053369664536624) (lf 102815008792731)) (node (lf 140200686117023) (lf 125359359688800) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794205) (lf 8191246156226359771144) (lf 1794205) (lf 1794205)) (node (lf 3227975) (lf 8191264178321450680342) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 1035937877538422856) (lf 7674737355146901635140) (lf 123708011454609)) (node (lf 56629748359235) (lf 136355147186282) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 7453232280287582666764) (lf 1892455) (lf 1892455)) (node (lf 3539327) (lf 6494019613846566944800) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 1035922481624170540) (lf 972878685319921696) (lf 1138821)) (node (lf 8338730055520019054755) (lf 139652205281406) (lf 8191327255104513048646) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 122055186694156) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243913) (lf 101164465848332) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 80999653353768227677749252) (lf 14228217942) (lf 7969903257133114802212) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 900825484362317888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 7453151213295266594824) (lf 1695823) (lf 1695823)) (node (lf 16174940336) (lf 7674638249566820237332) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161207443) (lf 1116994972638724124) (lf 855777394668585002) (lf 14161207443)) (node (lf 837768498751226002) (lf 8634112164368642523208) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368581) (lf 8191102041038283653128) (lf 14564368581) (lf 14564368581)) (node (lf 3375389) (lf 7969741119849947774998) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 125358554054700) (lf 999907981276201030) (lf 88521223397517)) (node (lf 106115624206496) (lf 1080983764853276758) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612319) (lf 7010429357724455305228) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440987) (lf 8191075029336124031002) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 123157383012448) (lf 7674737335355692335136) (lf 872488965)) (node (lf 125905692565637) (lf 125359359426656) (lf 8781650092559614853200) (lf 125905692565637)) (node (lf 114912455614661) (lf 122056528871456) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857656139946) (lf 909804097522712588) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647199) (lf 1008926172627337306) (lf 8191147093527231856678) (lf 647199)) (node (lf 1433647) (lf 8855419045659984740416) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7674521149379438624776) (lf 16040714443) (lf 16040714443)) (node (lf 136905708208312) (lf 882786897804951572) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 954862087519248516) (lf 8855355975473992138780) (lf 891813893100847152) (lf 954862087519248516)) (node (lf 16711688377) (lf 136353132757068) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 8191147077034557440008) (lf 5973401673) (lf 5973401673)) (node (lf 3309867) (lf 855785094336987158) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 1144050656337707052) (lf 1071978769453793374) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1144042956669141078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 5903651734897633214476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457383) (lf 101165405372442) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 125356808953914) (lf 8781650066171335786528) (lf 11074183301)) (node (lf 11879620745) (lf 1144042960293183594) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 114362765934666) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 6125012668180596998164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574581133446) (lf 126459139154022) (lf 7453376409769309945894) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1117024661869035584) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461164236816) (lf 693629116385280008) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1148553160883421374) (lf 999880488116797460) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5972959253) (lf 1035953269090598940) (lf 891809490222497840) (lf 5972959253)) (node (lf 1564735) (lf 15302557782) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 855758702970912776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7453367393773962166294) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 125357211942976) (lf 7969903271426765963326) (lf 1318945)) (node (lf 125907571875973) (lf 1053967672163516512) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772475619) (lf 7674566187574735667212) (lf 15772475619) (lf 15772475619)) (node (lf 3482023) (lf 7674584212968361459744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490069641) (lf 1144019867797536832) (lf 7453277329477995986980) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 125358554169402) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 7231754255613330292744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762365821102) (lf 7969714097152671875092) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715081) (lf 1144046256076603504) (lf 7305703380186586021930) (lf 10805715081)) (node (lf 12953460909) (lf 981894675970048072) (lf 12953460909) (lf 12953460909)) (node (lf 8265082710607389065360) (lf 6272631650169745866760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 1008905284121002028) (lf 891817192172601406) (lf 120407194820755)) (node (lf 1144019871287689390) (lf 128658163007594) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1745101) (lf 7969903241739952013320) (lf 1745101) (lf 1745101)) (node (lf 3260747) (lf 8191291199919214952470) (lf 3260747) (lf 3260747))) (node (node (lf 8265006124671624773776) (lf 1144024268595511368) (lf 7674755369545411149892) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 139654621593726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 7453250294686092181516) (lf 61029808136231) (lf 61029808136231)) (node (lf 98966515712011) (lf 7453250305681208459296) (lf 98966515712011) (lf 98966515712011))))) (node (node (node (node (lf 1138823) (lf 1144008872681259052) (lf 7231979448788838760480) (lf 1138823)) (node (lf 11611185315) (lf 126455917625430) (lf 8781650087062056714310) (lf 11611185315)) (node (lf 48933166964745) (lf 108861718052886) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551800392) (lf 8191210129628363997196) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 95118293082253) (lf 16644735111) (lf 936838889426518052) (lf 95118293082253)) (node (lf 26941055131661) (lf 1117002671636152384) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 666607518621007880) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 909828289731313684) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1026926278626246684) (lf 882798992432857130) (lf 1220629)) (node (lf 101716973625493) (lf 1117021363870974024) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 7231889363602151653384) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195173) (lf 828755799991205910) (lf 3195173) (lf 3195173))) (node (node (lf 10537361549) (lf 1144008871808516140) (lf 972888582535184458) (lf 10537361549)) (node (lf 4765294659) (lf 1035951066443415638) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 7674512144379207122956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244383) (lf 7010510430214329516058) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409392645) (lf 128654941151338) (lf 8781541979780278698016) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 136354475704416) (lf 1071978764487688286) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 111061815083046) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 5682272796012252938260) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1080983766665396314) (lf 972878685722574886) (lf 1302673)) (node (lf 7449485359) (lf 8486511185782886891584) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 8781325793804024987656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 210015244632158) (lf 8191246162823429537812) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 712727) (lf 981870486714236956) (lf 1071957878195994672) (lf 712727)) (node (lf 172627486793770) (lf 1117015866581188684) (lf 172627486793770) (lf 172627486793770)) (node (lf 136903762026697) (lf 909828288926007304) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 936849887629803542) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 1008908583192756282) (lf 7674728344649111994430) (lf 6375858207)) (node (lf 11953832472922519257092) (lf 1026943874973302874) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025179345) (lf 7010456379322219577356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309929) (lf 855768598575562778) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 1144016569262653498) (lf 7453232293481722200100) (lf 188423)) (node (lf 101166882275492) (lf 7379562422871689527354) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291233317385788735498) (lf 122060286967896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735759) (lf 7231817312605183361044) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473613) (lf 16644866187) (lf 7969903258232626429990) (lf 3288473613)) (node (lf 1450033) (lf 8043699260418551283784) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 6493974564656153624584) (lf 132505178595529) (lf 132505178595529)) (node (lf 3318163) (lf 7010456384819777716246) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275651919880) (lf 8855473069064303984668) (lf 8191264192615101841456) (lf 1261056275651919880)) (node (lf 4362592287) (lf 139652204838998) (lf 4362592287) (lf 4362592287)) (node (lf 14698504347) (lf 7674728314962298044424) (lf 14698504347) (lf 14698504347)) (node (lf 3473729) (lf 7453376400973216923670) (lf 3473729) (lf 3473729))) (node (node (lf 4362346513) (lf 136352328220736) (lf 8191291221909447508030) (lf 4362346513)) (node (lf 8412670172896167502018) (lf 8855473106447699329120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 828752500785184780) (lf 15772442787) (lf 15772442787)) (node (lf 3219847) (lf 7010510433512864399392) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 981894678989979720) (lf 936849888569327652) (lf 221195)) (node (lf 102816082665643) (lf 1026943872825819194) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 7969624018563054534664) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 6493992585651732906004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071633) (lf 8264916049926136627228) (lf 792726999885283370) (lf 14027071633)) (node (lf 132504104607917) (lf 1080973869248593992) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609772716176) (lf 7453223270889304653832) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3162383) (lf 8781370837496880168982) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 7084387488397454164012) (lf 999903583229689918) (lf 8043492070650799079562)) (node (lf 1144019321196232862) (lf 1053968770869837926) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 999881587628425238) (lf 3391821) (lf 3391821))) (node (node (lf 2617548835) (lf 1035940076561678412) (lf 936856481612562500) (lf 2617548835)) (node (lf 127007486189767) (lf 1117024664687607914) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 828759097855049740) (lf 131407143526567) (lf 131407143526567)) (node (lf 125354795687964) (lf 7305703374689027883040) (lf 125354795687964) (lf 125354795687964)))))) (node (node (node (node (node (lf 548869) (lf 1144000076588236828) (lf 792721502327144480) (lf 548869)) (node (lf 12013838499) (lf 119860995981402) (lf 7969903275824812474438) (lf 12013838499)) (node (lf 1035941177416278150) (lf 111059801817096) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 792710507210866700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 1144024265575612488) (lf 7305793448880598712356) (lf 1400971)) (node (lf 102816082649251) (lf 8855473085556978401338) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980293) (lf 5903624711100845686792) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662138928) (lf 7674593213570546450452) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812127763) (lf 918833290499686428) (lf 972878685991010346) (lf 1812127763)) (node (lf 132504104607889) (lf 1117012567777820744) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 6272640665065582018582) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 9371810775139363586092) (lf 936856486981271620) (lf 18143888236565)) (node (lf 175926222913568) (lf 136355147055210) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909938767) (lf 8781623031379431981064) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 14228553863) (lf 855771897110446112) (lf 1335435)) (node (lf 12148121765) (lf 1008926175378800730) (lf 8191327257303536304202) (lf 12148121765)) (node (lf 57730333745221) (lf 10067181590) (lf 57730333745221) (lf 57730333745221)) (node (lf 199018987479082) (lf 882782499758440460) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 7526974222789667537028) (lf 123154631229526) (lf 7010528451209908797478) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 136353670496320) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 6272568599774962565128) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7453340371076686266388) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 8043681221830785957916) (lf 7674755355251759988778) (lf 117110136348821)) (node (lf 4228177943) (lf 981901280690257996) (lf 4228177943) (lf 4228177943)) (node (lf 1540282755513507910) (lf 8191120055436793167880) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3227943) (lf 828759098526138390) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 1117015864433705004) (lf 999913478834339920) (lf 720662262378037388)) (node (lf 14161584323) (lf 131956697071702) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 6272568601973985820684) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440993) (lf 7453277323980437848090) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 139650057429118) (lf 8781559994178788212768) (lf 9463472261)) (node (lf 11879637157) (lf 16644866228) (lf 11879637157) (lf 11879637157)) (node (lf 119311039013001) (lf 12752191550) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856897071) (lf 7305586274501646270484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695883) (lf 1035951068658057312) (lf 7453340380972290916390) (lf 1695883)) (node (lf 7449600047) (lf 1053967670016032832) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 7010456377123196321800) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310388927) (lf 909808495569223700) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214780949) (lf 1117012564825030684) (lf 7453367408067613327408) (lf 2214780949)) (node (lf 105015911211163) (lf 1117021364139409484) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 1071957875511640072) (lf 136354006204616) (lf 136354006204616)) (node (lf 3359035) (lf 7305766419586253045782) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 136351925567546) (lf 7453376422963449479230) (lf 10671579287)) (node (lf 117111747289283) (lf 136354744451162) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101206689) (lf 6125039685380314759180) (lf 15101206689) (lf 15101206689)) (node (lf 3457387) (lf 7969903251635556663322) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 1035933476472012864) (lf 7453250307880231714852) (lf 1368199)) (node (lf 1400875) (lf 1116998273186922554) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 5903588682303826657288) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 6272613642368306118676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288604689) (lf 136354877988966) (lf 8191327237512327004198) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 981901280421822536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353741) (lf 7453205256490795139080) (lf 132506252353741) (lf 132506252353741)) (node (lf 3383707) (lf 6272613643467817746454) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 9371999917527620468764) (lf 936845486496284720) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 1080983771564343386) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843419) (lf 7453376393276635529224) (lf 1843419) (lf 1843419)) (node (lf 3227973) (lf 8781541974282720559126) (lf 3227973) (lf 3227973))) (node (node (lf 123708011454623) (lf 981894682009878600) (lf 999903577860980798) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 9372026976508780085344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 738667311682322444) (lf 125909249589412) (lf 125909249589412)) (node (lf 3441023) (lf 7969741125347505913888) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 116559776374828) (lf 891813892027105312) (lf 548899)) (node (lf 15235080355) (lf 128657089003626) (lf 7969930297422576746566) (lf 15235080355)) (node (lf 48933166964805) (lf 108861046964236) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 936849886958714892) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42333143965709) (lf 136353133158476) (lf 7674737337554715590692) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 1117024661466382394) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432077) (lf 7010429355525432049672) (lf 14027432077) (lf 14027432077)) (node (lf 16175186096) (lf 7674611227969055965204) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161191059) (lf 1053941279321047068) (lf 7305766430581369323562) (lf 14161191059)) (node (lf 12148170899) (lf 1117015866312753224) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 7453232278088559411208) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277083) (lf 7231871356900223533078) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635348) (lf 1026932876769853484) (lf 909835988728627270) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 139654621462654) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862863) (lf 6124985642184786214924) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490135) (lf 7453205266386399789082) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 12080300043) (lf 8191237162221244547104) (lf 1597603)) (node (lf 15369412773) (lf 1080983769416859738) (lf 972891875701358672) (lf 15369412773)) (node (lf 48933703852041) (lf 111061412429856) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 7674755338759085572108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 16644104278) (lf 8781415882289246978086) (lf 253969)) (node (lf 96768634470540) (lf 1144019866924793920) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040730831) (lf 7231799291609604079624) (lf 16040730831) (lf 16040730831)) (node (lf 16712122584) (lf 7453367392674450538516) (lf 16712122584) (lf 16712122584))) (node (node (lf 954862087519248530) (lf 1117002669220233244) (lf 8781559999676346351658) (lf 954862087519248530)) (node (lf 12953526453) (lf 1008918473160179788) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 7453277314084833198088) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 8191147084731138834454) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1117019162968637484) (lf 118759604682840) (lf 4228128799)) (node (lf 15235342531) (lf 1144040757645852758) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 7453160222693544607756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3539297) (lf 936849887898239002) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 102263910219834) (lf 8191327234213792120864) (lf 10000375941)) (node (lf 11879637129) (lf 1144040761269928038) (lf 11879637129) (lf 11879637129)) (node (lf 972891882211819656) (lf 122058542137406) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192090855) (lf 8191029990041315360788) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433759) (lf 136354475335776) (lf 8781505954281794551846) (lf 1433759)) (node (lf 16040468655) (lf 1117019164310814784) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 7674539163777948139528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204243271870) (lf 936830093333495828) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972959255) (lf 8855446047466539712540) (lf 7453376415266868084784) (lf 5972959255)) (node (lf 104466155389082) (lf 1144050658485190732) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 7674701293364533772296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 855766399552307222) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 105565196566592) (lf 891817186803892286) (lf 14966579351)) (node (lf 125907840344261) (lf 1117024663613866074) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 7231844329804901122060) (lf 15772459235) (lf 15772459235)) (node (lf 3375473) (lf 6125057710773940551712) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205138888510980100) (lf 136352327852096) (lf 828759099465662500) (lf 9740205138888510980100)) (node (lf 58827026554915) (lf 1117002671233499194) (lf 58827026554915) (lf 58827026554915)) (node (lf 8634004080183119200394) (lf 6493884492663606050824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762366017742) (lf 7305631310497920057364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715085) (lf 136355146457194) (lf 8781650069469870669862) (lf 10805715085)) (node (lf 12953460911) (lf 1053958874459881544) (lf 12953460911) (lf 12953460911)) (node (lf 132505178546321) (lf 720650714149552136) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293449) (lf 7231844335302459260950) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 918833291573428268) (lf 999895881279586352) (lf 102814874558611)) (node (lf 140200551866543) (lf 136354475966560) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843413) (lf 891787499989942280) (lf 1843413) (lf 1843413)) (node (lf 3260743) (lf 909809595080851478) (lf 3260743) (lf 3260743))) (node (node (lf 864779649745649808) (lf 1053952276047937608) (lf 7969885260326791331908) (lf 864779649745649808)) (node (lf 56630687899719) (lf 1144042963514409066) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 828755799320117260) (lf 61029942616135) (lf 61029942616135)) (node (lf 16644136967) (lf 7010528447911373914144) (lf 16644136967) (lf 16644136967))))) (node (node (node (node (lf 1204357) (lf 1053936880133685292) (lf 999900283084193824) (lf 1204357)) (node (lf 1351717) (lf 119858847760470) (lf 972886378143219782) (lf 1351717)) (node (lf 57729796874311) (lf 87970996813846) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919610052710) (lf 1071957875780075532) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 81000833945388945089052676) (lf 123159530496096) (lf 8191264186018032074788) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 8043681241621995257920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 9371783744745506291740) (lf 8781505956480817807402) (lf 12013756563)) (node (lf 101716973740197) (lf 8855473093253559795784) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368533) (lf 8781397851398063046664) (lf 14564368533) (lf 14564368533)) (node (lf 3391773) (lf 8191102048734865047574) (lf 3391773) (lf 3391773))) (node (node (lf 10805813403) (lf 136353670332460) (lf 108864000032838) (lf 10805813403)) (node (lf 869299194036617376) (lf 136354072313942) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144037465621479630) (lf 7231790286609372577804) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473755) (lf 720660609754202138) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 123157383045216) (lf 7969885240535582031904) (lf 1409359877)) (node (lf 125906229436549) (lf 1035951071677956192) (lf 999917871512141912) (lf 125906229436549)) (node (lf 119310502125765) (lf 10738270240) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857655943338) (lf 936825695286984716) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 125358956437594) (lf 855785095410728998) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1117012567240949824) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7969669054559328321544) (lf 14966972615) (lf 14966972615)) (node (lf 16711876792) (lf 7453376399873705295892) (lf 16711876792) (lf 16711876792))) (node (node (lf 1237015) (lf 1117004868243521564) (lf 909828291610361904) (lf 1237015)) (node (lf 136352328261812) (lf 1144026463994560588) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510288969) (lf 855785093397463048) (lf 6510288969) (lf 6510288969)) (node (lf 3457325) (lf 882806692101259286) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 864793395116638266) (lf 130854232637544) (lf 6375596059)) (node (lf 1613893) (lf 136355548889174) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 6125012663782550487052) (lf 15101321433) (lf 15101321433)) (node (lf 3178857) (lf 7305766421785276301338) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 1035930178205564986) (lf 1071944679627227168) (lf 13221666949)) (node (lf 12416491657) (lf 136355549446256) (lf 12416491657) (lf 12416491657)) (node (lf 58829979639883) (lf 122059347443786) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735783) (lf 6272586620770541846548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 128658162409578) (lf 8191246172719034187814) (lf 1187857)) (node (lf 12819226791) (lf 1144050657679884352) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 6051252706886319079432) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 5903651740395191353366) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 1080989265364385820) (lf 8781541988576371720240) (lf 5972860937)) (node (lf 4362592315) (lf 128657088397398) (lf 4362592315) (lf 4362592315)) (node (lf 190221619118106) (lf 8781505937789120135176) (lf 190221619118106) (lf 190221619118106)) (node (lf 3375425) (lf 7674728322658879438870) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 1035933479491911744) (lf 8191264200311683235902) (lf 4362346525)) (node (lf 125908377247941) (lf 136354744500320) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 7969714092754625363980) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 6272640670563140157472) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 918844284475113544) (lf 7969786163542802956324) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 136353670447162) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7305541231908302716936) (lf 1679437) (lf 1679437)) (node (lf 9372026984762097385646) (lf 8191075026037589147668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456905) (lf 139654620831870) (lf 7453277332776530870314) (lf 11879456905)) (node (lf 11879686289) (lf 1008916274136924232) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 6493992579054663139336) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 125356406571052) (lf 909831590682116158) (lf 120409073901723)) (node (lf 1144019871287689374) (lf 131956697890928) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1745053) (lf 8191264170624869285896) (lf 1745053) (lf 1745053)) (node (lf 3293515) (lf 936831192845123606) (lf 3293515) (lf 3293515))) (node (node (lf 1008911880453079184) (lf 116561924227148) (lf 909834883848290372) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 1117021365884239974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1612349146718330950) (lf 7969759128750899150860) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 98966516621340) (lf 8191120068630932701216) (lf 98966516621340) (lf 98966516621340))))) (node (node (node (node (lf 1204359) (lf 105565196968000) (lf 7453340377673756033056) (lf 1204359)) (node (lf 12148056227) (lf 128654940913750) (lf 7969930299621600002122) (lf 12148056227)) (node (lf 57729259986953) (lf 111060741341206) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919610052680) (lf 855760901994168332) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 112711552868493) (lf 16644735115) (lf 8191327236412815376420) (lf 112711552868493)) (node (lf 24741897609229) (lf 9371846814931498893376) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8781316786604770230280) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 936849887495585812) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 8486367050803601473564) (lf 7453376411968333201450) (lf 99516339626131)) (node (lf 101167217918116) (lf 9371999941716876279880) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232775721031) (lf 7305676339897124077576) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 7010528442413815775254) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 1117012565898772524) (lf 999910180299456586) (lf 88521223348365)) (node (lf 5033730115) (lf 1080987063388209238) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621381278) (lf 666609717644263436) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277151) (lf 7453232287984164061210) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 128654941184106) (lf 7674755349754201849888) (lf 2483134469)) (node (lf 11745419427) (lf 1144037462735044704) (lf 11745419427) (lf 11745419427)) (node (lf 119310502125705) (lf 104465013653546) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856929895) (lf 5903633724897170210836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 136354072682586) (lf 999900283486847014) (lf 1433745)) (node (lf 3154468903) (lf 8855446067257749012544) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 5903651732698609958920) (lf 1712209) (lf 1712209)) (node (lf 210015244632126) (lf 891794097059708948) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 86871553228934) (lf 1008892084881113116) (lf 7305766433879904206896) (lf 86871553228934)) (node (lf 172627486793754) (lf 9371954907919625748556) (lf 172627486793754) (lf 172627486793754)) (node (lf 136904298930377) (lf 936849886690279432) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309873) (lf 972878684648833046) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 125356809289786) (lf 7969876249829001691198) (lf 10805829787)) (node (lf 1459205866317692932) (lf 8486511200076538052698) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 123710025179297) (lf 7231817308207136849932) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342697) (lf 7674728324857902694426) (lf 3342697) (lf 3342697)))) (node (node (node (lf 319495) (lf 900825487650652224) (lf 7674593222366639472676) (lf 319495)) (node (lf 96768164659336) (lf 954868686601584698) (lf 96768164659336) (lf 96768164659336)) (node (lf 113813212455107) (lf 14899019870) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735727) (lf 7305604288900155785236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957261) (lf 139653278654590) (lf 8191264187117543702566) (lf 5435957261)) (node (lf 35737416622125) (lf 1026932878648901704) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353743) (lf 828750301493461000) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326211) (lf 7453178242589612261398) (lf 3326211) (lf 3326211))) (node (node (lf 1261056276323024904) (lf 1117019161894895644) (lf 909823888732012592) (lf 1261056276323024904)) (node (lf 8523358271) (lf 1008926177526284378) (lf 8523358271) (lf 8523358271)) (node (lf 122610245066955) (lf 7969876220142187741192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506497) (lf 7674737329858134196246) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 1144019870549000256) (lf 936853183077679166) (lf 6510092321)) (node (lf 7822338331541218279556) (lf 9371981940512506298464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 7010501415318493364236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 7231871362397781671968) (lf 3416479) (lf 3416479)))) (node (node (node (lf 352267) (lf 981894679258415176) (lf 7453340379872779288612) (lf 352267)) (node (lf 129204361732267) (lf 1117015865373229114) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 8190984947447971807240) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 828752501322055700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027202705) (lf 8855211860285916020764) (lf 855785095679164458) (lf 14027202705)) (node (lf 132503030833297) (lf 136352864321608) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 7674584199774221926408) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 6272631657866327261206) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539944263818) (lf 1116994973712465964) (lf 104465953521726) (lf 8043618172539944263818)) (node (lf 1581121) (lf 1080990368634110054) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 8191291192222633558024) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457357) (lf 8781650060673777647638) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 1053954475071193164) (lf 8191327254005001420868) (lf 2885984291)) (node (lf 127007486173379) (lf 1144050660498456682) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 7010555458514021908492) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035913685531148316) (lf 7453277327278972731424) (lf 1035913685531148316) (lf 1035913685531148316)))))))
set_option maxRecDepth 524288 in
private def p38240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee686391411f7244446a68f491c32017c15c807d0402038c0d98107006a0a7413b93050e621cbc39a85ed0fae1f743d086db0dda1bfc39d86fb002201bc05b82e501320ee41f584c32376471c2cd91d2a76305ac9d7d33304f54eb6942859ea757194436953a7a74e3e7c9d4c3271dbd4e9e03e81b5274a42cc8558f131bda0aec19d8107053a05ac13c9333a6661c3a9d2c1b500fa017c16183271e5a32cc7918daf01c60cec1008035053a09ec398872f0e6a1f5c3ee87a10dda1bfc39d86fb00de02dc17282e3012a02640eb840b092a19ec26184771de63da407e84f6a74742ec9d0c3271e751de63aa8778a73f01ec06e82a1007e02529cec7d70e3e086a9cdc02d07c94e6604281cb27114e5e0e0813ea72b070406a5301882e4c0298ed31d04f5493e043924ea4a70134929539385aa19e2966c2a101ba4b329c8c05f04794e3e075849b016d4e3612b82aa8e071c0c05b538b81fe12ac06a538981fe4e1e25680d4a70b0d7c489538385e203529c0c0d306f94dfe166837ca6fb1da4374537b8e161daa9bcc18503dd4dde14c82e2a6c30e849b053758ed61dce3ee8772a6e7021c16480d488e30224238537181e2035217fc2ff01a94dbe07d81f0a6db0e3c0f74475811211d29b5c4ad0b414d969b28474a6d300d404c53678f0213429b2c02301a91c1e38380b6a6c702dc37e87db0dd201ba9b0c62308b94d5e05e80c326ad4d7e98b8784a6bb0a6c17149878dfa02da4bec97d06c2261a9adc30307294b46968823ca4f3015493c5359a62e1cf29abc48d014d4d561c082e889a716a426947538f961d4a96dc011016e4b6c36c53538f421cd296fc08725bd4d46084934aa69f0b3c33c534d81a613ea9a5c065039e05029a4c205055d4d1e0849322a68b1bfc05b52dd867602dc96e8164a6870b3c3465341878a089299fd3170ded09d619d8274a67b15fc2a9533b80fe09d299cc35907054cde05b858103c14cd63f287498fbe1d22999c7cb0e654cc604a932f8e6a1e8437d532d810603c41549306a56b1f943c9c7df0f251d1e95a87468e0b1c1405b52898f1e1eb43f5472d8e5a4a2417146e787061b9c3a3532b8b0a1b02994c0ef25c94c9e25780d4a64b03b439152c9817a030c964532380ca073409f5321871603d40f7531f84ee4c7605b92db0e5d4c6e3ed872ca6331f5c39353178fae1bb298ac5a303c14c4e3f18746a62303f4987c5c903ed4c36068837ca61717d42928baca5d71cbc97582e4a613012494046f58fba1bd2965d2cb05c94c1e02880a4a60b01fc02f820125f609dc39293038fba1cba973c05f25f525860d58189016e025c37e87db0de51ca606e82a105c91c8e041804701491b7632089608daf1c8c39486d70dba1ba43b892e68e031c0405b52e7a5ce01ba980c0b707e61c0497fc7d70ed94bf639487a10ee14bee100823ca5f3073497bc06502894bd60cf81ee950f09b454352f3874214941fb52f181aa00940a052ef812a0b8c976c6f525d71f7439d52e9811212a406a473f8dba1cfa973c00707e54b96041819f25914b8e3e5870ea5c31f6c391470b8fba1c2a96fc205052d1da63ed8768a5bb1c2c96dc7dd0dfd4b6638787cb0ee905fe042817ea5af042409f52cf810e4b3a96ac6dd0e514b4e3f287c38fbe1f0a968c729016e1b7438252cf85a60a4a966c2e3259702dc39c87db0df94b2602780a4a58f02fc1be47d38fd21a1c371c6e30fa50dde117928e830702140c1437586ee033c1ba52c58cae1b3a961c20d041e1a8a7b3cf671e2217c47b252c18d4a4afe19a86b0a57b14f435752bb83b216ba0c7c163031d4ae607e81f4a56f0fbc29346e78dce1d5a372c7ab0dca1d7c1c252b58dce1d5c1c2432d865a4ace3ab87418fc61d02958c13d06591e463c887e30e294abe35286cea55b03f41cc474f8f321eb43a752ab8fc61e42370c6e10e8a0cb23c4c7e30f114aa61a6834f06220a42953c30705e60352952c02b005a177a951c21305aa0a42950c533253f04f4294529d85a60a3a94dc2d105214a6634b87e18a761aba27ec7e10fc61f3a279c4f3018213f294bc017005a0f7a94ac34d06a2021c10282d305214a4e1b4834ca4b70eac92d5291811212c41d58474a51f0cbc18f528da51a35f420b8d6aa51b4a0c6c0841b1ad100060028001057208f4945c2e50e464a263ed8738a50f02f40608598a50b030406881f0a50710b420a8d6e880301a4200528180c603d403b527f86160c7a104c0c7019a00c2103c20704121a8a93ec0690962100293dc6a50b2d49e618e812aa4ef01a435786a7081149d603180fd088e01da939c0f5038207ba938c68d0d2a0b3c25d80d4a4df043c284526d838a166235ac6a70d6949ae2c185b0a4d303d40e081f0a4cf03d4031844500ed499618e813483f3042409641f383f202f40f952638a7e1ada930c6a50d65497e2e084ad09f549761678676a4b70224258846ca4b308bc2f55257838a16ec0f8525181120e94928459b895601a421a83a30805165e2cd80d10b2d49560e285c1095a1672929c06301f2110c03b5251890612a42364225846e0894018524f85aa0a4a926c20b051d13b622a855689b7136c27680d4a4971f8c3f04119823205f2924c5010a0600c2923c357067949168f491cd0bea432a921c20b05a20912920c57f0aa148fe26384cb1679) (ReplayFast.packedGroup 6 0x3e8c03e805f00ca1bf4084813f017a073c03b82572256419c9bc92cc8dfb37d4746803d1fea3e8c0c480e700fa4bbc150825720cd0b8e7fa83811f4606d415d9103008e03b47fa80e71f4601f402f806500ee095c833912d03fa0b8c084813f039e44ac391818526f202dc96886fd0be61f6c88f8719087e07842d39128a6f3126c2519127087a447a391c0ed05561c8a171c04704ae419c0fe80ed01063fd40738e8d00860b8c14c87230af202a2171c2e3273a1cf22c0d39d0e6108f615d807f04021d9c11e85811b863e3c14e871b84ee1cbc3ee873b0e35160610082bb0b02383480880dd053a062484b53378206042438792e5a5ca06240c38d9aa5cb374c0c58e708b0308042c0829d053646ee12b8de28b030aec03f833b04f61cbc3ee873b0e621f5c38f871b1ba6037484b818b0b020124738509780fe0cec13d87350f421bec387800301291c6e15d91ba8b0306146e9818b1ce20424095831d25ca3f4a11ec5811f5a080403f82bb04ae3e6414d823d04ed1606100807f00be0aec0da833b04f61cbc39a87dd0f421bfc38d871126f21c3c0b48103212e0aec032901101ce0e040f0813f016e073c2c0919ea12f1cbc3ee871b0dfe080403f805f0576019411e813f0536095c0e78fd3212e039c1c09336a6f303b410081850e460a6411e5331a022061c74e51bb81ce0e04171423d8e5e1f7439d87310fae1c9c02380ed00be0aec0328077047a46ec07580e7207e49a6822843d0be640ca8ddc2bb05c60b941c090450be61a0c819843d207d434613b872f0e6a1f743d0873b0df60b8c04a837f26f11db614e829b1bc51d9e03281c102891c3e03f81b506764ebc0b2470d81ea49cc391938d0721162e15d90ab1f3e06d419d858b1fc60e04073833b057642ec03f825720ba07fc14d872d04f5162e03f8065038204fc0158025002e040c08981091d0a162c6f680dd053a00f40c58279a66209e22c5c06501ea01dc2c592690ae2029a2c5c40b01ea01fc0c281650e1a1c3c3eb87cb0ece1ccc13d8279001e00140ff829920ba02a412b8477064208e41e783bd21a10b9e173858b218e45047dc91111e920ae403e82010eda407c07391bb1c320a740c482770e6a1e8437d8095007e4d728ddd1771f721db480f9315008e03b415c8063260a053c03b91d5087e46ec8ec53158536095c83f476d80fa1db470c931526bb41fc12b9176a62b0ae403e8201053a09dc983c7310fae1c7c972476d81ea0ae4031804722ee095c3b6907f00ee4764075829b23a64c1421e91bb8be6471a3b6c04701ea080415c806304ae41fc03b91d905364c142f98277238e1cbc21e87dd23a61cec34182e48b17162c85983271e59162e2c5876d23760aec03f8201064e3b7c6d7833b04f61cc43eb871f1e760a7410082571e064b9601f821a8edb0aec8558f9f1e2637b403f81b50676017408380dd053a09e439787350fba1e8437f873b0e2202dc0b281850312062c7f18e8501ea4c24171837f03de071486f938f0946436c21e90d48b17162c3b691bb864e3c8a3b6d3a9040201fc15d833b04f61cc439787350fae1f743d087270e761c443b680eb064e080402f804701da0aec0318f6900ee3dbc21e823d0be63d723b6c33b036a0aec9d183270eda095c7798f0307024d723b6d3b901da4e34391458b808e03b403190ab1f3e3c4c02e858b016603ac07390db1fc649d486e91bb0e621f5c3b6807724a6102c21e90d121aa148c1ce83f0a3770cec03f82bb04f607fc82e82572745162e7898107036a42ac19d807f0576162c0c281650e1e1f2c399827b03fe417412b90ba8b17011c03180ed00ee020c15d8723014e4c1c14c872f0fba1cec17182e506fe0e047f181f321c2138434190da85cf0b9c2c590c722823ee48888d4d1e92017c15c807d0402038c0d9814d02a2052480f91d51d4e03bc0cf92e523760a648eb82770e5e1f7437f873b271e0b8c8e9837f0b9207ca324c07d2761162e1738649216642ac6878f9f1e2601fc19d81b5020e4c540b581652766061403f82bb01de4c1c2c593a721bd162e39787dd0ea21bfc2c5530780fe020c13d827903fe0a64983905ca62b0cec03f82bb26294ece0a68fe2a74f05448dd90dca62b1c3c3e5873304f205340a482991fc64ca4742464985ce020c02f82c327460c9c76f8f2d19663c8c03e81b501c60cec100827b0e621cbc39a87d70fba1e84376871f0e4e1bfc38d873b0ea21c4411e80b70bda12549d3854d27663db49db8ef307024d541b182e30cf6192435c829905363dc4781867700a202fc06780a50b3a061498a53b7836a03bc0e293b706fe07bc9dcc07d030a067c0b281051c914ede0e280e305860d8c17186b90532167499485bf1c924ed60ab8f6aa767038c05b938f09463da47ae859b1eaa00ec037842b1edd4e9e03e816b02d2040c0018105030a3924027812b063a3c0c14d8218a74b17140f951bb838a16fc0f843b98d2e18e2173c3b9274e15348dd90b32156343c7cf8f131bda0aec03f833b00b6038c0da8035053a09e439787350fba1e8437f873b0ea21bec05b9369012a06140c48fe30b16437c173837f03e616fc92ac15121b90b9e15d836305ce1ae4260925521b5162e071805b057602dc9c7858b21b60d8c1bf815103e6172486e51bb864e4e9476f44098b7e07ca1f5c0690811)) (q (ReplayFast.packedGroup 6 0x18c0e187cb244a10f49ddd1a10be6463a9dbc25d213603bc0e1838b03ee011c03b806301d6020c3e5922509c20aac0545225a44617cc2f89205271a48920a1c143180d135697b8cb2828703bc05b81c3010630f403184d504ae426c0a153b3840201fc8cd93b19d3a468479d81b30296467421f918f0be6423624c87de828708040a192ea89ab0974077804700ee080415b875109aa067c3e5827725d64c84398908d00864e72934c04724d201da9d7c5c703ed4ea625583eaa74f034c1b9539784021db497582b704ee1f2c84692fb1c6a160434180451c5e494c711538f89d61a529c6c2db097203529c5c1c326f315cc0fb537789c61a52975c2b725d609da9b4c57901514d86365859ea6af0e2c9ab535d8d960b6c1bd535781de070c9aac1a303dd426e14c81a3264942660158113064208e2849c2db01a9135602380ef053202a423b829b0386080415b838b04ae42640fb80770b8e168c20590930d0613543c2878326324c0c973827b0be20ce484d91a385b60dca0a1d1a10d0619fc8cd81432345423684c86830be6424c21e908ca6433b1c34185f31d8210f475b531581e6123405453058862438297ec04f026a15d405647e3853a0adc03f87e3000a051297dc03f03fe4bce04a932f04ed4bbe03f829b03fe051296bc0fd03e14b463b08384a5470ea41d386a2a53b160413b529b8316261a941c7ab0b5949f607e84f4a4cf102c20352658816152292fc5bf0b9244ac24d9126847b013c11e4987820a1c3a4b0d2fd07e5051615b81448fc701ec97747df80be4b423eec0db12c11b5e03086d68e1f0b04387427580fe09d2269c49b09a51f6e15d93548fb302049b047d789424bca3eac06927151f3603d93688f970afc98247c7885e4a0a3e0c05524c901be02d806e82cb01f40b2409980f6026213bc07f04ed059e03e816682d701f40b543f380c20fca04ac07b0129116e040845a87e301841f843f780c20fda1fac06107e905a603e816888b3020422c409780f6025a04dc07b01351eee264848084f701fc13d445d810211723d9c7d90f651e363ec878c8e8b1f643a247098fb21c223bec7df0ef91c5e3ef87168db71f5c36d47ad8fae1eea38fc7d70e3d1d8e3ed89868ec31d8c3b047ab8f5a1eaa3ccc7ad0f311e3e3d6878e8f7f1f543e347b58faa1ed23bfc7d50efd1ef63f187c08f631f8c3d847558eaa1efa3c3c7550f0d1e863d087cc8f3f1e843de47658f961e7a36cc7dd0db11c763ee87648dbf1f7438e40118dbe004236dc6db00211b6636c8010a49b0b4c3288369052d490e02993568ea3070c990473b8d4e4af239ac08725451cbe043929a8e5b021c94e471b81fa497a236c08908d902b604180ac8153020c054446f811211ba239c08908e509160338244852f021c14b428f810e0a3a148c08705210a4e04382928e1b021c9264295810e0a52201c069080501de0318076814f020c05340a581060292055c0830155050603281408233021408c417d810a05f20bdc08502f506060428180880b01a4202440780d2101a37fc6a70d5d0b9e1d5927c85c70134933427980ce490a11ec19f0e19050e16d9326816f0b9c0a190c722823ee488882b900fa08043b3901f01ce02dc70c829d031209dc39a87a10df6025401a803f26ba353205bc767203e02dc6a681530e4e3a9a0a2c72d04ed02de02380ed22821d9c80f80e71f7206ac888820100fa0ae402f806500ee4bdc0e791d7016e1bfc3ee872f04ee4c548bb40b7816e4e3c25191d3087a471a0a1c2e7028a08f40a18fa7216643dc701807d036a0b0c19d820104f61cd43d0871105c6162c3a8414385761d9c0a18f9f1b863e8c7c7807b053a080438d414384f2050c39d8d2082870aec0328201266e050a13cc07d057642ac6878fe31bda0cec0718189006a0a7413c52cd8382425e03292d6847b0b9c11e8fa7216643dc03e81b506760b0c100827b0e6a1e84388813f0ea33ffc3a887271d251d4603e8105030e059209fc065038204fc00b81030df908f60a282e7047a34843b3873b9fea054c3938e8c8e6f176c018472782121bb603281428c8b1f5439b423d828a0b9c84b806526ee08f46668f8f02a64b34730423d80ca1914966823c8c8b0aec03f8201067609ec39787dd0dfe1cc43eb87270dda1b6c0da805f020a1c3c0c38ce701c600dc05b92fb002201bc24a85ed07360fb42058403206508f615d807f04020cec13d872f0fba1d4439d86ff0e621f5c39381b500be019464a8e7101c60e0405b92fb26aa0d8c24a85ed0cf6191435c8ec90cee02fc067823d027d4dde0328d0f1fc6054c74292cd8212050a37ec0ef01061c3c0c286fca12f1d9c173470d81de020c37ec0a70ae207c211ec103002e0cec03f82bb010609ec387872f030a1f74052873b26ed0516173823d1f4e42cc87b807d036a0cec161820104f61cd43d08711028a380c171858b1ffe036c0c49097053e41d412b91368b1701949cb42e380fa040c084816503163a4a0a2d0f7058601f4100833b04f61cbc3ee86ff0e621f5c39381b505c63ffc02380ed00be019403b92fb22be17cc8a7843d22b203a405b849b22ba073c0a242e380ca0704386813f030a040c387423d85ce0aec2c5823d1f4601f40da87671fea039c1c082e31bea062496686fd22054b36019804b20ce0a8497746fd9bea) (q (ReplayFast.packedGroup 6 0x3cb40a48e9283c30efc05b81e11a421c8c7468d7b1f923fd288fc04f09853f269a3814d1e453f0e218912c9af7070c11e47238e46054c7fa4723899a052479144cd83864bda261c0f3034a123c05341e1877e02dc2668fc3098613340738c3d016e07843919347029a3dbc9a3804f01e64f1410082b704ee1f2c97587310bda17cc30a93171eba01bc2cd803b1ea9130e6bd80ef077e02dc7e48fc31af603bc7e48c3d016e130c0f0509387461002261c1ab01ae080402f9093268e05347b484c31e06457c14c911ea2bf080497586831edd451e1d183dea23f0c740d292fca23700bc1f05093817a054c0a692f71c913f260a18f8e9af70efc05b84cd1af63f0e66681531cc24d1c0a68ede9af7133461e80b703c235ec00b804f2646054c0a68e4889870adc03f829b007209dc975873126064c5c9a284c300dd35ee39193471af605347b74d7ba68e06ac073820100be0adc03f8083029a3da4218868325d60a640548477180e125424c849d09363d747b890931ed91c8e0a9814d25f23922266c3bf016e050c6668f8f038608f473092f702923b7a1dfc4cd077e42cc87b82bf008e03b403b925304ae102c21e914722be41d48a780450be60e743e592e705321c94054871d08ee0ef21dfc4cd008e03b439190ab05720efa620c2b90be219fc9459390877f01dc9298257081610f488d912d20ce447c02281fd0be60e749c887250e3a0efa391c4cd008e03b461e872300ee095c21e8fc91f323f0c14d873f8be61f2a266c0b70e7e42cc8ac808300c603b46bd8fa700fa43dc15f820100be011c03b840b22be13347ff81ab01d2458414c80a908ee1f7c3b18c410f02074426785a922b935ee24d8d7b03a245728b0c2bf0402017c13b87cb260631049a281d109364572266c0ed008e457c03b840b21ee0afc1008fa700c6020c0e1838b0ea207dc0cf81850b464bdc7498f2d020a06cc999833918821f2c97382990e5602a43c384771af6133433e91a322c135ee24a849d01aa0b6c8b04c418be217cc8b0938d229d1cfe39f8c40980f1d8c9b3473f8e463e7c7e2820101d6095c7e48f990d064c82391c06b03c11c6616d867689ab047c10f803085d330f4023807709aa10f4174926889ab011c0a180e7035630f4100805f056e01fc26a870526a60ba413b44d5808e01dc0318083028602dc60381552336467424c843f231d0ba614c840883c3050c61e80b709aa1c8c05f80bd01da03cc6b993471966041c02780e70356080402f82b700fe4f24382876326a61cfc38c827704f60a6414d8339278e33f41b9831d06fe4bf417481850d0207846bd85a926354f269a38cb3020e06ac10082b7093612746bb8d7b0d964f1e1be833906a24ccc1858313030a04aa9dfd3c3278d1c8e05b8c3d028613540d280b7187a050c26a8723277e097a9e3c70526a609dc9e2c299034a02929e1c4950936126424e8d771ace35ec849c1d100d2424a391c257034a1c8a9e0c49b09463da4902814f087e487a990c29b25d5301e24a8ec1093612747628ec903a2424a26acc07017a03b464a814709a94c6e3658d76980f080415b8c0704ee0a6c98d9320a44b48941b9531b84ae4c6a603cc07264332540a392f91965301e023807704ae301c98dce81028e4be47814c07856e1cc498c92e704021c7c073829b25d64c84021821a88134da4052414587460faa0a1cc2f028a050c61e80b7180e02fc07e80e304020adc204919b1c1a0a7401a827725d61cc49a993170df601bc26387cc88134c6c0e180e304020adc1c59347276e1bcc3748409053a00d43e692eb00de131c62a44098386080402f8e2f1b5e06cc08381511c62434403f827b0e664c0c971934502ca126c0c284091c654c6e10082b72786383414e93c1263609da9e1c1c304020adc1c593b72782366c0a492f71b5d4f0637486f301c60a7401a87cd012a4bac037818b098e3b029dbc20126364d5e13d90d186720dca603cc3d0402050c05b81c3189205146038e0c9893038c15b807f053a00d486841458286038c61e80b718924f0c7389011278a02fc05e80f3207e4d1c77981070366080402f82b700fe051414c829b1fa60c7497e818526ae09ec19c837d06e60dfc9db87050e7e4f0417453578e664c0c971934502ca126c24e83392086411c365837c828b080402f82b700fe09dc0a292eb26060dfc340934526ae0dea9e2cc49016e30f40a193c31ce206940278201056e02949df82991fa609dc01c8580a787052497c8ef2a6670594999827aa7831a0c82253bf863a0144053857502694ef681f93b7893a4d5e24d90470d96410a624c0b726ae31229cbd31700dd388e0d98151268a3b0c24d85bf1d89304625c83a30805301e0e1838b0edb07dc2b981ee828730f405b8143185e301c07580dd18f238bc9298e231c1a080415b82570eda378c13b80450b01301e6038c11189149a69dd87ca982303d410082b704ae1d443b6818504ee4d4c37d909b00660254608509ba72e01da0a1cc3d056e050c67380ed008e01dc205909b016603ac81f9253087a40ac8229033073a17cc4b092e6a1374044076820104ae3f4c822829b0f964bac9348683207d050e61e80b70386050c075909b1ae608f464a8d3d01de070c1c581f70b9235d40a584d4a44b0b6c366509b81d603bc05b8083008e4edc12b909b00ee) (ReplayFast.packedGroup 6 0xfc14f8ffea1bf4e549d150bb816e040485d8d3d016e040485d8fad016e040485d80fb21be49549ec838d2715495605b81012176437c0c280fb057e020c02380772766070487b82cd071a0dec9e481f7092a163c97d92fca1ef458408050df81f6437c84d93d8a1bf03ec15f804722be01dc93993b2a17742ec86dc259199942ee1c786f701f6080402f8259192a41740f781f7030a4f5416692f9196606cc0a58d750b7e35dc24d92fca0bb06a40e181c51a9a4fe46bb4f139bc63a1670c86db20fd378e3878de3020a1b6c6cd46f79ae609648cd41018202343c37b8fe302a6053474287271e2537b61d783ad0d451bde0808d0f016e1bdc07280d921b637b482e911f1d09417607d814902ae42ec78990dd071e3e7e0e0930e8def42ec05b81011a1e4fdc74280fb00b63e7c1c7905d1bda1bdc86d9255030a43dc86381c3268e437c0fb50f785821b6c87b5255871e03ec0f98e8121bf172492a8f128def040468780b71f3e016c9fb8e8520ba37b41c780fb21be070c0f7818521ee00d414f80950dee4c5c982806ea1bf41746f6838f01f6431c87b81b5058207fc36d931d030a126c0f781c521bd41761c780fb2652067c97a82a924ae07bc0f990c70b8e417486f81a921b607fc9fcc49b26394fde0a487671e254b7603f82c125b94c7603f82c106764c729fad30304f54f6e07b80492652067c17a93db03e54fce0d18e80a7e3123c0d180a6a7df4b346d747cb853217b43e553eda74645da9f5c38f2487171c0f9502b810610ac20f902b2066490c3ea50d1830a43429f4d2a307bd04fe100813ea7cf12ac20153e58aee04c29f1c43b080d4bd60e192f4a7c3036c70653df9c1a036c80853dda02203a48cd53db8ae2029a8c7d2cd231d4f668bb820126d94f5e12c93d59a9a261c64a53d3992a061c67353d18cba1b329e7c6970d614f3621f8076a797096488153c980ca073406a53c788623dba9e2c5c103ed4f0e3b38edea71b4cfc04b536da71a3832740c1c126d9378e6f1929b1d014e766d7929b1c914e561008e0d259a4e3694d8e9ca6cf199c3665333996634f49a39321192a0ce40829332a6c3062436d825319f94d5e2e785e2a6430734166838906e54c7e3288636a63706ac0d98ef28b170e3416681c306e6162c983c11306a14bf615f820100fe017c382935326ad4bee0db919ea5e70804977c1b3253b041c868d0d126654a2e031807f01064c9406a8299092a4c7a92fd1a3199946ee1c78faca34709647d6518f84b24e8a8b0d17704021c3c0828e9ca2bf0bd4992515b80ca4e528acc1b50356407a89bc0cf03dd44be06984f4a2570e3c96693a2a24f07441b950f784a6417284dc38d211b070c0f74101820242ea83ac36701a9419e16681d127113ffe0ff929c9f8709547d3c0a70aea3e8e0968135021a0c7a749c6770cea380e2ea86389af7194c06a410184b202de08080b7226d312625187de987b05040168400816f040405b9102898312dc1f543ed896e101a174c5cf0c71050e2ea860e816f04047d68c3d04020ae405b829d04ee4d4c37d80dd00fe017c08081430356062489387051892026c0208d3d230a494c8cd84c125d502de0808fad020238340a18101016e0ba469e8153029a0fb474e42e9828606ac0738c3d0572040405b80ed008e01dc174875183c20fb69a38f3a83c3080403f814f233a10fc22393bb231e42348cd4101816e078408090b321ee0fb47ff87511af634ba3a8ce0321660afc7d38fff0312036c36d825720e91b6e14f92fa87db43dc7d3807d1c060e2c3a88d2f01b200d47d18e93268e3cb40d9810702a2456c0d081c304020afc02f81f303de17242df80bf018245648ae93b709361ba438087df00de1b6c2f6840b07da0e6c201914e9f47070c0a492f71e59312601a80d925e51d461c581c301ea4de43a8410183c202dc61e82b9189204047d18dc304023f0c73093471dbe419c0a68ccca0cf3e8c10082b91b860a7413b8257260e3e627e1c0e7031a00f47e141018202419c0a9814d1d1a4d1c7915067857208048338035224d419e0a98d9b268e05346d747238956424a080c0e7020237d4690818904ae1c8c01f9066987311fc04b472384ae419c0fe82a10e45040689780330006040461c912a820344bc0198201035601f407381d50572017c0a3814f213631e464a8d75053a062497d804104ee33f46ad930326a60c7428c93450df604c404d8025005a11dc1ef844102024f0c6b9509b800600cc61cd09b0312039c14e82b925f6095c61c512f84020ae48938c79225e4be46d7512f8572080489381471b360124083909ba37608040d580e70572085c977837f03ae4ccc84d8339225b02fc05e8372a25731e4659803d268e3252893c0e703123f0e14e92f2989330f415c81e1016e3f0c7d18dc31f1e080414e80dd038609dc3989353262e1bec8938ccd006a01bc3e692eb098e312407e8fc4a24f095c3a88f99030a4bea7e1cc3d0572017c0f080b7028637d47fa80dd038644b4690915f0716070c03e81b302a244a49888df5006a449c89587630dd23f0c037512b8386125492f849d093644bc9b0912aa2bf4bdc791512d81ba095c3a89067030a07f4150803f0e4702541dfd39d0ded078605b83bf03c234bc3918d7b1ffd3f2625584009af7054c0a68e93268e3cb2391c4cd1af6)))) (q (q (ReplayFast.packedGroup 6 0x19461e815302ae4a6c8208dd31d0a020c82180d5094e0b3c8234c3da2b2388c98e84950676378c73881591d863a1475b843b18793a162de934b0b32040c324c54d0c91127602f8201057e378c97c8de322b2388c98e849d039e3a140a98ec9a07e126c821449d892a378c0328ec902a64a6c81f8dd3093a020c0789047059e0352764c4951bc601947608e85093a3b249a582cf004a4dc499b4e859d0a3b02711cea702a6407a6f1cde31de6054c7244de38292053473846db83c2040415f80b71bc6388c73091bb1e063ee40e186da9e0746ec15f8f030db71b6c7d64f03864e070476f46db81f607bc0c2819f04a6370c36d8f989c4705249e14de3816e03ec0f08101057e08046f1907f1f4e388c0e181f70b923f0c9458f029f8703ec0e181ef033e06149a3912b02a2094c7e14e23816e04040f08de31f4e41fc7118fff03824fb27ffc0fb040207bc0fb81850b92468c781d2cd1e75388e07d82bf23ae033c0d481c1038a3c0c7a4815123aa17240f98185033e388a781c2bf0402017c19d931d04f61cc498c83271eda129c2518f711eba4b9c34585ed0612166c14c82531eaa3c0c01d8ffea3af03ec15f820103de07dc0c2819f0b9249a48d1c10702a2468a7d3c38d1f4d41fe05b810103c2378c15f820120fe070c8eb928b212e3cea945c0fb071a070c0f78185059a4bba8ebcde303860e3416682bf01f607bc0c2819f268e4bcc895507f81f63e9c83f91d7035207040e292e522ed475e0f7818522ee08043878103020e050479d507f857e080402f807f251606a40e081c525ca474c8eb849b0e0a4d4c13b829926523864129829f20fd4b96100805f263a0c9c8b0528b81f60afc0f78185033e388c15f82010e1e041c934d2cd225736bc36d82531e05437e7b4849d1ee13e9e1c7912b22ed3b161c780fb2652067c02782a91f4d378e07d8de31d8a42540e090df24af0e349d750df9d8a1bf68bb82010dfa4db2762cde301f60e3c76281c303ee172497b8f139e2605249da4f139c9205447614ec5871e03ec15f820100be437c0f78ec5030a020c1298f12a1bf08040e090df020a05240ab8f491ed61c3c2e4818503e5437e75383271c913b1686f80fb03de07dc3ea81850b92170492b8eb79d4e3b1475b81b509464c7286fc0fb019e0b3c0f781f7030a17242e090df24af04140ab91a38e1e475286fcea71d923b140da84a72639378e07d82bf1bc6437c166838d038607dc1bd91a31c1a00d49db86e900de466c21891a0a34742541668083279212542c792fb059a4bf284ad0951e75437e6f1820122ee4db46f191770dfb080415f93a11d3a07040a08105002e1bf284ac1491d39378e07d838f1bc6070c0fb82cd057e133484a8f691c9200dc9db86e9278e01ba84ac1c3036605240a88ec11d8616fc97e8e8589363b126f1c2bf0402017c84a8de31d4e38640c58e2384a63a126f1c38f01f60cec13d93031c464e74740818504a6378a711c07f0292417476081851c4607ca84ac38f01f6425486f8ea702924fcc7a450df857e080402f833b036a4c7413d84950e664b8c19390df038207148b0cf6909363db286fc08303de035403293b8a12b03ec0679354a0bb041c0a4870f1d4d078608082bf040202dc82e81e1199a339c3a88d3d199a425415f90df0986468a84acd3d1ae642546a682bf22c203c48d15161857e437c0d5916123474d8463c5161857e080402f807f01064efa86fc04f00aa31e492b8cfca12b06ac100805f263a126c6bb832726a232ca3a8cce7035632549e9814726664f520f0c101016e07848d180f7212a012412c8077087a1d4485d473f9ba63f4c8229033053e1cfa3a8c0f704b21d42624d0452066410c2f981b7189142ee15f8201277645dc973833b27ea1c9284ac255057e096485d82cd21be03dc0238077087a49a414c9325015245842718308a0f73a7480881552339078605b82591f5a02dc080825904aa078483d4fc39c621b6c84a41e1816e07840804751809201dc15f901103561d420f0c1e1034a078412c82551f8641ee15f8e0d202241ec92bc1890db53f0e07b804904b23f0a0f0c0f7234609640f090bb034e0b34041804700ee458415f820100fe466c80893b103564f240e6849525f945860d382f526d1078612a80f7057e096485d82cd03c2437e97290de83c342ec15f820100be01fc023932500ee0a6413b9303202206ac0f0928b268a07340e893c11ed942ee9989160a0bb040415f80b701f6417485d9255261e495c9c55395859a0c2292bc1c3038235341938cb2a4ab040405b825504b24c2421e9255033e4e548c7d18f24ad4e5607d82cd071a070c0fb84eb06120a64934525584aa0afc9ed909b1b8649547cc50bb81f60afc10090bb199a32549ca818527aa0e340e181f70b9217046ba8d77029606dc99953959a7a03ec1c78e8103e632cc2e49305829635d285dd1a301f642ec0c2825922c20e340e193aea17703ec12c90bb03de07cc0e193d9008e029c2708076a1770e348af93d8a0bb02dc07d8101057e080402f90bb260a33346b9905d261e4e2e0f78185033e31e436d8cfd04a634f2987c38d22563532982c101057e02dc12a93051f324f6c92a8dc2a60b02dc12c825502020afc84d8185033e437e70686db20f5426e12c825501f64f6c86f909b24af0afc70c907f24ab) (ReplayFast.packedGroup 6 0xe8420f84cd87e64df403744c3838a03f49c3449d8076038c1c4c42b00dd0d8e2ea863284f7037423e8041013109de13b8ce701b2374a13bc0e101b631e20f0c047014d04fe167868b095e19ca080c561023102de2ea8674815f0a6c0ff92ea80db02dc03690ab279634840578ff502a6053474687271e4502be88180af02024b347914101815e0e3c07d83272222070c0d081ee815f4f2c6908e8d02923c8c07d838f038207dc2b98e8080db02dc08081e101ae02bc07080e500da036409f903f1ba6404415f8201223e3e3c6f18e7104ee407c9919307264109de082833b0e1e09ec0c28731265a1c7c7e982190532029400b86ec827f09dc09f8fad027e0d8c7068ec5033e490a1b1c13f212a1bf40e09256827f0e3c09f8dc306c639840a481571dbe3e7c7e3413f871e080409f836327de041c0a88e310b9207dc0f981c3030a1c3c70c4363833e4faa09fc20106c607040fb85c9027e366c0ab8e30827f0afc266813f1d4e055c8ea43639e2617240fb81f30386061482e8e49130e3d2213bce2f23360e3c13b8f6902920544760921f033e4e9213bcfc5057e133409f91d2815f02dc92f80af03c2040405b827706c60e2469e81e101ae040405b8255009201dc21e849d27c21cfa24ec04909850e2612c8ce701b6447c63c4363857e08043a8825906c6111c83d436381ae01dc02393de84ef02bc0f080b727ba127412c80e91ae502be0f080b704ee02bc66693db24aa370c06f8fc4815f09dc057836324aa34f21b1c0b7020209dc0578c490386425c37b4277815e3eb405781e101ae040405b827706c60e240e086db071a1db236dcd3d27b2011c03b843d21750d8e2e48363071a162e0e181f686c734f493a804727b109de05b86f70b1607840578e23016e02bc69e86f704ee061487b4277a2be49ca057c0b721b602bc96680b703c2040405781c125f20d8a057c6f703c202bc06b8101057e080405b838f04ee495465981070faa0b340e190d103dd09de1c787810db617240fb81f3038609da36dc259260a1b6a37bc1e1016e1f2c07486f68f9702dc76187cb03c2035c0808c3d016d1f2e3e580b71d86078405780d702020afc10080b71d6e3b24166838d1e76070c0f7818525393b2669e80d71c46011c03b843f21753ade3c08eb7038609643ea4eb78db604141c780af01ae0afc100836303de0b3486847cb83c2040405b87cb1d6e3b0e24e90109d6f035c61ecc3d18920e340e181ef033e388e8cd80df1c19312669e82552136067c8c74c3d81ae09641c78cb31ae6037c63c92f50fab0c9c6a647cb87121b6c3c0814b04b235d23c0c25919651b6e12c8c94893b0964673436381ae08041b14389a33a3a740a58f3a86c70e3c0f78277830a4f5a0f0c1e10db609dc7c781531cc205343938ede84ef1b6c0f08101016e127413b83630f024d1c15f820100fe4c6c1c480d10faa05640a68f6b1eda3dbc61e87df0be617c43e54c3d894e128c3e5cf710f963d723eac38901a24c6c15f820100fe3bcc82181512082411462487cb208e129c2f887de8f9710ec07f868b0b8613ea1c4d31b059a03fc15f87cb02b205347b58f3b1eda0e249db92fd0de6125425384a31ee23d7434587d508760c2427b8083053211dc3e68dae8f974c6c16680ff057e080403f8ef3208640440a8838920824bf46248495094e1f5421d904700521a2c20187cb06111e069a881d1059a4c6c7118159029a3dac79d85bd07124bf43c086cb1ee2129461e8f5c9c4707447798f0302a241042de84ad03a2167c3659047094a40cc61ec43b0df7145c2a14363816e04040f086db04ee12741b186fb0e4e074a3a9c03900dd1bee84b915901fe0afc100805f187a0cec98e827b092a4d4c37d8e2302b205347b58f6d094e128c7b88f5d059e1a2c3ea843b010613dc6d78477006a062404b43638db602dc08081e104ee12741b181cf187a1d4c71141438cee050c33a4753829a073c0ac8f6b04020afc19d827b0e624c642568f6f25ce17b42f993e31eb91cde2ee873686c7425c2569159057e080461e833b04f61ccc97187531c4605640a68f6b0b7a1e0435c836303ae05a460fc54d0b311e062de8649895a167a13bc2bf0402017c03f8c1f059a192405e81a9039a074475b814d1ed23cec8b08f6d07121c143b193530f0209dc14c83090cf63dbc21884d29d6f01fc81f8ec920221c0498b82531fa6411401c843100dd192660f849d0c92425c166931b1d86053479d91611d6d3b0e1668ec91d85192624e9351183e0b3415f820126361924781814d1d6e3cea781c2cd1d87404475bc38925f919261668649029a3cec86f83890d960dea324c49526360b3477993bd020e40441c483790b420ce43244c1f893a1c9c60f4e859d0a126c25192049d0b488424c9208983f127460f80d122b20afc100805f187a0cec98e827b0e624c5c98c8e23029a3da424c8f5d25ce3a142f6803b07d60e8c7aa4e85857e4b9c03785ed24cd17ee2fd86010d45307e84b8c3d1c46053460f4e23864e3bca61ed01f029a3d2224ecde3093a4be46f182bf0402017c711833b04f61cc498b8c3d019e073c742810502a600dc94d870f208a374c0c2902b00dd3a1610082bf1c460cec13d87312632456402f931d092a39c475b81591d864b9c21d85ed080d30f68ac8e23263a125419d80ff1bc6)) (q (ReplayFast.packedGroup 6 0x34406081f6a653198c2ea86088913122486dc3a508d91c4619d829d0e220594001800d21b51c4638892e326a61be413a800501294c862a7816aa1b70adc86d531d87661a8a987c05707c20f9428c844ea60b12d431583b308dd1e5e3df8796a5e3019497847918f22064297ec6a50d5d4b1632b929d8d521b3293ac44d2752114287fc1c320fd3e867e98dee9e4b17342f14ee38bca178c02c8ee29c070c3c09183229bdf160c2a84db181460aba6c8c3c507aa00c2461c017273522d61af8384915b014c05648a38112021c7014889a31a351c2099198909b21343fc484f8106021c11982b0909b020c04382f51023089c1564801844e0c923fcc7f910b61fe46ef88010d62031c06286a70d4a4bec1dc927b109e215c42e88b510b219e432591b4900f15fc9894801900214ec42648019bbe1ada3fccddf100e230c3fc88110d660ee44008816902314ec40848018c42031c06280c30d4e1a9440a867906fa2074325836123011fe66ef857324d222243fc88a3100209b4043813d1e39228e044808705d21ff2444cddf0ae6031c0618085111215340b188a30d661a941dc85a11f66364413688ad0b1223c26c8c087010a3e82451c025002a14ec09685c524e922266ef8f250ae6022404380851b623644136806d1bde0ee4359853b0a7e022404382e924d2020c014801507c615c42b385c31146222409e8dac8773022404383b89bdf159c45d4d91818a030c0128015010e43fc1be856f0d4a1acc2e2812d1b2136c62b38355253a1a941c986b30b7e1b42461c8070ae6377c40d88050ae2020c04288910126159c6d888c0900f201c6ef88c30aea15a4460881b1bde15dc4024def9122020c04280931b63058c6dd48c3900e227a459c6a9258922561508dee900f201c4598577112922ce40387f91166201c6ef9305018e030c04288a30b324c3a459cddf25fa377c40386b10d4a229e45188a70b0622ca403cddf100e230c2b69307116936b698e8db108f236b298ec47b08fa3d5a461cddf11864c1e35286b09187377c93480c7018a030c1be859f11853c960628027048a234e35386b09187021c0428fb322fa0cec09e8f24900f377c06380c5018602149828599260e1a941be88b51f6645f41b0929d02c6201a45ac8d3116a161446148d38afe1624469531b87424b6a989c13d1e814c3e0b18fb2a60f377c35853059bbe4bf635892fb818e030c04480850d321a942cf8564a5eb492c35f52cd86c23f0a851c3030d2942162cc86d2a0e3193c3474e59845e17926c9ce691cb206246c94ddf866a4b326decd911b7a0cec6ef4e6784560ab23d0c083010e0bf415747059e360c9c851464d8c9a1e843824e579c3e0a7c8424ddf8106021472b8dbc9b930a7c14d8dfe9b73377c14e90709b23021c6dc8d910312062c7334d919b72020c0438d91030e3722979c4550c494bbe22a85509b1b38f46c681891c7d42ae4608569113d3c8e136845522223c8c19390aaa5cb020c0128015010a4f940d352cd865e211272bce57064e38f476b818d1b41395e04180851f0239540c68db68e9b1efc3a64db98106021c0428db91f06063472b52b586ae0d8443a529d86c2230a94dc0350ac3127c2b0528b8112021c98f4e6b844e0ac26dec083010a36566de8d951cd6062c6e64f898dc21f9a6decdbd1f1149d604180851f0e36ec0c68e58a4e709541cc5269804a030c0a04e5b8ca21a426dece5b031a36f26cac18703123652933c58310a1497e02980a88423084410986a2a4af1a8c1098350a4ab15fc921c7930f4a16ba910c07f056e1c12904c49f07420fdc9ba845ca40b03fc27c51d7858606f438051d381ba039c63351bb8b4e16ac6bf4e1988f211fc70c51a381f646760e180d4a31f03ec0e280d4a2c3462421291a4a2bf12e4203515985920a94895c205051d447e0258076a20741fc06a808506a1365e23d84791b2d154e95a8552a1ef0a6c99d40af8c4602ba86dc29d21b5437e02a8130a1b70254997933aa1a3181412250bb8366041c0b2501f807e407a84dd35f09a1425699f8094a0ff021c16980d4a0f718d4948505d8db21baa823c29d05c9410e02c8030a05707fc14f933a813f0bec04f82aea03f11ec1508099038f4bb41724111838e04440a04fff868e1cb27fac62706aa099c1a54fd38f2e1efc32086249f8b03c40544fc384da190488b4fbb83420e4a7dcc4bb24b93e9e92586bc9f3f16bc7ccc7ab0fd53dc617a83989edf054c6a84f49866a1ada09ac227063d04be09a8017025d3cee32086be9e270f3c2f147178e2e1e921f3c2d306f50f761ee801b07cd3c0e07980a89dc70e941ef4edf8d5e1a5c2f24edd8d3e17a2764c30b06a13b1611983229d870b6433c4eb786061a3a753c22f06493a3634e85e50bc601641d383de9d030a141a847bd8b9e18ca3bdc7bd0ef539c63d285ac9cc30f442f14e498ba600c2717c3030731388e38e87829bc7077c2da4d3d8ba6174401842ff85da0bfa624c65f01a930f60938322930f08bc18f47d5a6261c523e5c2850c691e062e785e48eff0a141a547518ca21a3239fc77f0f2d1cc610282908e3f0bd41c8470f895a13c406a400980be1dc497f92d50e0200249c846fd874610dc20046f780a6029a36dc6f703661b6a37bc6f71dba06ec7dd46f7837206d40de8ee28db706dc0da8f4c8ac3) (q (ReplayFast.packedGroup 6 0x485c9fcc5170a954fde20586d70826107c20e93f70a9248029fbc41d083e1844932840b0dae033405d939b27da48ba308d2650816033405d86110826107c7678eb527db122c27a4611a4ca102c36b80cd017601a475c8ebf09ea10cc2158ebb1d5a102c46d83d70a95183630886970c194f9606480bb03ed4f8636b93aea74b3cdc0a6900ca26b10ac20991969f1b440414e91349b8337047c6818b1ba137060c681871b8149969d28431085e499420586d700d2152490b53dd829a40a29dbc06900ca3bc40a48e6ea74b1b5c9d293af8a6222ba9d2c06924ca018c6b5840b0dae1522932c6d724c94e6e28c854aa4cb018c20b8419082a49946c250e58d524e92630cefd190e31840c48c849dfb3bf4633818b197d3bf60c6818718c93b9603480631a76105c6a24e8980d2018c64e841719251b5e36b813d27c24f7443d881f8a7a224a36bd0e527c2032474480bb03ee4f7440f939b01ca0334064806900ce019477c8efb1de23b942cf84990be61b5c2668efd27211336007800509993bf616282c31dfa1b2c77650e5a7c2032474480bb03ee4f74032806321ca328c9cdd3b70a7a4e6a872d3e101923a2405d81f727ba01a40338063027a21ec43188a5275e14f49f68cef19b2339487285f3064e22649f28ce0a7c3032474480bb03ee207c9f093d3275e04f49fac06900ca018c65d841719614f860348065086210649edcf65029a40ea9e9c06900c633bc20b8ce4a78f01a49e38419084a3ab29e3c06900c6324c2068c908277019403193d2827304ec09c92da9d134f749ed853d066a1ac435390e5278e3a249f08898a7b74f6c19a881f00c61ac487293c727e7106420b8d88a7b74f6c03292bf066a43947a053dda7e6207c9ee93f500d2018c6c1841924294fd687286aea7d701a403284191ec2053481b53dd903e12fc9f593f3019202ec03293dd066a07dc9db93db1ded4fce40f84bf27be4fae0348063089d4d6603480631b0e17d46b54f17a6b20b9240fcf1721ca207c35753e5a6ba18427f3c06700ca018c6898f15029a3f9a9efd3df114a14dc43d53df8a6614d444050e5819a03249ef4f17a7ca0cd440f93eb00ca3de478b90e5019202ec9f7c1f7029a413a9f5c81f1e2e4fac9f790e500ca032405d81f702b23be29f7c33527c94fae78b881f02a24396034806500c6360c65c85231ad93c5e40f93e500c6229478b93eb1b06439443193ed819202ec03181df03ee33b2872c06500c632e40a790e5071633b29f5d3e5066a4faa05bc60f016e18429f5c8a510c64fac06480bb00ca077c0fb8ef8a7d7207c43188a5019202ec0fb81df02a2413a78bc06500ce018c8738d1502a23c5a9f2c81f27b94f862f991b2a7bb0334064806527ba4f940a893e11e814f9606680c9235a4f8635993df8d4a167a9eec0cd0192018c35986a50b3e350a455cd41029e32aa40fc0cd0192207c2cf88aaa7a74f2c9e98c8d00ca018c9ebc14719554f4e03293cb00c6337a9e5d3cb029a054c72153cb9cd205247754f75996a051c64b4e7782923cf2455c0c901764f5c9e588ab27a64f5c7ba85171ced3dd69ee83351ee94f76034814d20a640e420f93db827a21ea9ebd3d31156033405d93b1234d4f560a69016a7a722ac2a14f7580d201947be8f631df2107c9db4e7780ca018c727ccb91cee33b2455c81f019a032405d853d0b3e22ac7278f7527970cd40fb4e4f819203342cf801f0026393c09883312795393e03280631c9e32e473bc1471935393e0328e7702a6393a9e5c0c9019a167c74480cb00ca007c009837b21ca39dc0a993d51c9d4396032806319720c9c6a94f7580ca018c6768e771df122ae7ba853d0192207c066859f1d1201a4033806311a622ac87293cb0d16098a455c0c9019a167c03288aa9eeb032440f80cd0b3e01949e98f7511a622ae98988aa9eeb207c06480cd0b3e14f403180bb00ca007c00993d719723dd427c833503ee3be40a98e4f27b315e409653d78a7a04f44494e77819202ec00f80130292053419a81f71cee4f5619981309d13032405d806700ca018c00f80131a2a3c5c0a4814d217e3a247f48131066207da9e9c0cd019601a403385ed0cee4f2c87690d70bde43ba9e5d3cb243617c490e53cb8be617d491e50e580d2019c91992110be643927d3cfa70f454f1e0349194a7871b04941d2830fd54f061af86c1277f0e0c9d1c7610fd9207e9d193070666207c0ef8834a77b04f4452481f8d4a4c1c95f8333103d4e8e35280c901764afc0fb93a300c633b40348ce519de019c66c85f300ca328c193813d19c21b2c30888aaa7474c1c19993a3104d4eee2d993b9a6fa4a829dbc88103be217a9dac327204d4ece0a681531c954e8e05d86a5257e033429e93a3276315d427a53af914a077c43153a9827a3b9477d85f31de14e9603480670cae18429d1c0c9017607dc03293a52746220442f887b03be04f477a53a580ca3ddc0a6904aa747032405d81f700d2019420f8f5f2743053481a539d86d20e529cdc89703be21829cbc2331dba0c7a9c5c06900ce4e1e2e6860ea6fb1e243d1537585721f7a9b8c6d727214ace9598384a6db1a743508214a6d30e7420783f0a6c307f49afc2c527214d562bb812aa6a34e5c3c2533f808e03b403b53378036008c014802f24921472999c4b908054cc62ea863aa65f) (ReplayFast.packedGroup 6 0x1d7a308c06319221704205814719d618446af840d1afa171c06680c901763592308cc91081647c43088eba9cef17040318e771d6a05240a58d409d6b39dc648806500c632ac20e8f3e9cef170408e813b00c6324420580651dca32ac20984191e6e3ad473b4ee58b820524a0780630b82052408e813b08163b9475ac0cd01763ad2772cee51a7d467e06680bb091a184427a5109a36a467c31191089d6b17249f64c919d6a1704648814900d201949ff4eb5881617046489265278e052403480651d694f861708386a78f033406480bb0b9235966b281f0a76f4f84212842b24254ebe12985e4a4cb1704932811d276e324275acf5f08623d923fdceb50ff5499664881530b81324603480630b8234ec6488ce500c601a403291ff828e32c275ac5a924c934ae15c87028db301fc10086d8992332446954d658af213d2695d3e500c601a40328cb10716352c03383271a1932460318069192217146b54c9180c601a4032814b1961184601180130ade50222e0c40b019a02ec03480630b8218448ff8eb5278e500c27a8c91275e324a648c40b019a02ec27d806900ce019403184a3283232446858caf1ac650340dd85250be6338ca0d8d2b0d1618346b293fd118d506e2f982b901ce00241fb800b001e4dd2a0cc40b019a02ec27a806308224ebc64e540f80d2018c7445403a3fe3ad403480632816500c6ac540b9b16358c2068d80a80735a42118d6ea80301ec15c80dd0e0d3a267448d3aa78f3ad48ff93c70c214f7615c93dca78f007c00985c30ade15cc09693c6a7f301940318caf081a32d26c5c4171b154f1e03193c7192d4f7615f8d189ea732bc2088cba9d6b18449fc85c327f2102c7a9842b1d6a18440348ebf019a02ec9ee53f99ea610ac2128eb500d2484a04cc2a101313d4e75a91ff00d23d4c9f0d40123d93d4e03491ff1d6a1844756840b019a02ec7a993dd89ea4ebe28b93ae9ea701a48ff8eb50c2201947a985c927b93ad620f8419082647fc8fe86111d6a172420f841323fe4f840a690309d6b107c20991ff00ca3ad49fc814d1eb54fe6a069030a7c301947ad51ff8c2247fc205802300264f6628a83dea3ff1844a0193d923fe4f8420f848b1d9d4f86031848b192d4f668ff80630832105c64e51ff80d2018c8ff93d91d724f8464953d98c22102c9ec53eb8c8617da9efc35f0d7d47fe30885c323fd4f6628c93d8a3ff102c75dc0cd01764fb2759c14d1cdd224e4498d3b0852460a449c41d081e34e2308c40b0046007c00986110ae215cc2b783df112604b47594893803e004c096806900c6224c64984291d59224e20e840f19211846308840b019a02ec27a848b11264f7c759c06900c6326475d84131d65224e20593f90c23170403491ff281650348f8861111264fac907489380d20194214842f23da3d7c28d85211125503606480bb034207c2a05c01f002615cc2b7812ca7ff3d842198f64a737106c2138d58a3ff01a48ff939b1d7610bc75c539b883a106476551ff80d2018c9cd8c92a3e301a40319415281946ee8dd91ef086647ca8ddc42927fd3d66209841f083a4802308c57d00d201940318ce51ad646ec65885211149170620585c10c223d648f8940f0832104c20e940b23fe16e48fc541784021f7aa0ac41d083e1064917540f9eb247c40348ebd0c223d648f885b9281d504e2f89360a5cf0afc973541190c20b8444d540f80d24854219921aa3e33d64034806323e24a346b7806900c650369468d8500d2018c94684151b01502e01180130a3650262b883dea3e318447ac85b923e1501e6b7840f1ac54e866b58d5f082236128f8c06900c6360c6b6841b1b113d6630885c1081601a4031802300263d649d085bd1ada362420891f11ac1500e28c93aea7433d642e080632742500c6c485b70c2150166b9847d18f5500e20580630046004c20b841123e235729d0cf590b82102c03480630046004c6b493a1084647c46ac53a19eb2018c0348d6e9eb318447ac84130856109403493a10b7a486a9d0c06900ca48447af85bf27413d662e08f590c21500621891f2a3e314648f853d98046004c8f8d3af07bd3d662058023003e004c7ac851927b20f7a7acc06900ca3d6420c91f11ea616fc9ee4f599eb247ec7ab85bf029a40b27acc5bd0b923d640a6902e9d1335142088d388c23184474453ff8856485a75ecebd085e10c490b4ebda41e10cc90945c180d2018c2e08c931d7a3ae49f0c4311d7d3af62e0861100c601a46498ebd1d7e10cc75d85bd1d131b5c46745c18816033405d85c10832104c20f841d1da63b3c75a8ed50b7a4fb22e0c0631936102c2e086d727be152464c45c180c6019464185c1190e053c7448c988b8316fc2e0939b9932105464b4e898b7a3a2464b46118816033405d80630b46499430886d727c24e6c64b8c9909ea15d42a0539ba7c2168c36b8611081601a4031939b0a9235aa9f0c5a327c14ff631e806900ce17bc30681df1d6e219a6c5c4111ab935966c584111ac94e6e308939aa7f717342f2539b88164e6c9fcc0cd017613d42ba93af803e004c9ec539ba4ca1b5c031939b275e35f29cdc06324ca102c36b939b1aba10446c047dd80fa1f729fbd2830d79184630892650816033405d806927ee4fec219842b27f247bc9f6920ea7f31b5c9fc53fb88161b5c9d780690dae))))) (q (q (q (ReplayFast.packedGroup 6 0x11ca293c52729e71e343ca54e5832605f2a46c4a9291952561eb85e2a9275254a728575292551de2c19476a9e31614a6b54ef8bb21a8aa76c5890b062e82a75c351069a0b4c14854e98d360d32a73c42d084e106c8f654e58ad25252a71c5d304421792111c5d304461792a70c2e70c1952960ed88b4a92b5254a668a0aa5a7192ca5292d30d7d50f6a1e8290a9bb281c50a8a0929ba2832a6fc69b0c1d53762c194d6a9b70dec1a554d7a94a4b4ca6b54d98ae605f41a8543d8ba650f2a6bc64b0d7953562c48b9aa9a715fc5d554d185220d2aa49d49308e1533e34d869f0c115336a33949308e9532e3cf8770a993161435e54958ad65252a63c2530d2953161828694a9871a3434a863d05ba0e1c3ac87c30c4939262f585e507b23922a60c303072152fe3d68700a6874d0c34a54bda77e4f7a9a7c68d269e1a52a5dc69f252952e69d786b0a96f0c0c9bb54b5860a0352a59c2d506954e0e1829382a963138c34654af8d4a1b32a56c53f0d5d5256a4a8a0aa957014405654a98a5e1bfa98ec3b12639529e30682470d255256a339494a94b192c31254a3849a1a3aa50c4eb0d19527e29786b685a30b44148549d80a2029aa4dc2dd0555526617c9482a92f0ecc2ef549588de524e2549491896a1a32a47c1e105655236a33846ea88f12a4a23548b8d364a4aa44c4a908dd521e1af8bf4a90b0eac258846ea5a34b443f6548384560aaaa17c3a5285d5026a0486d09103170444054818a6a2c72a3fc60d0d5551f67cc92baa8f7076448e547981a20deaa3bc585172151d62e0888490bf170442f43418e9e0d02a39c75f070d39c63c98e70a8e300ac0c144e589ca0352a37c2f9056551b6016801b0261519e1d9946685a30b24168543b842650ea5c2ca07170a283aa1cc7bf06aa50e2a35c3cf1e4951a607e84faa8cf0e942f15465896a19d25c2cb851429518e1e7942ca8c31734a2b545f85ea50a2a2ec6430d792e165088fa114112df65be8b84a8b7091413054598a861adaa2bc6a70c11515612b945384b20aca752cea50d023a7a5bec64316f951461af89ca962f19043258b16a89f04f47a24bdd8c82192c5ee4b7f8c82192c5bf4b518b0616145a8544d8c82192c52552218d4a4f423e3d2210f8d2e762c48b9ca2c345846a0544b8b66512695587a2a88f12d4348544585f60acaa21c0cf03ed510631f8b82a87f0fbc2fb543d840a17a258dc2f505652c5658a8b1a89cf139c34a543b840a1792a1cc7e90d7d50de1ec82350bd150d632186bea86706fc06a54318c7a1a3aa17c22b0bd120962e08824a85b08ac2f5542b84561792a14c22b0565509e2e0887885a30b54347420b84160b4414b54258d4a1b42a11c5430d5d50860df81f4a83f0be434a52dd85aa19d2388c2bb0e21135611684d4a13306d496e4dc9821242626dccdc91b71475e02f91d68fc703743f154018d3e0d329b4c4bf26d1026601f8098a377017ca0046d980be1b626c5c41f1b153d667ac91baa64306dc9904c3981be30e28d1c2cd234509d6160827489a703a426947db81ce1f6a3ecc49f0fb11f5e03087d69ea7072c7a94ee583963b928e9c0e323a5434616c90d0a83b0d7c360535d83a24d72753c32f1d4d4fc607793f08f9b03643e6541b86160d2a080c1cb02011cd631687348e1b0b44386541985220b541648692a82b0964349540f8bea1332a06c4b70df9502e0178244a8131a6c1a554038d621abc3058609096e1bf412485e6a7ff1a9c95f53fd8d321aba9fcc69f0c1d4fd607184cca7db0c2c1a653e581e602aa9b8c4b505aa18bc33944cd899a4dc29ecc4bb03a21b2c2ce51a180aa04ca885d1a1236e188c88553d381fe03ec2e553c78c2a2faa9b4c419276d4d7e58a8b190c7e2c7a58ac6430c822c52946c5cd0c11488675e928c8f8f3af46c087c71b093af6a0a8ebc83c303b40f0519f8bb200c27abc35106f91cbe105872e9ea712cc2b1859c9cff176c23086329cef07341bd467184060912337c66f01a619c2711c285055532467488c8d04aa39fa267c42108fe010424c839d099e4da43b5871d0775133e210847f0082037c29983bb1c46133a44cc07d020e06cc96d47fb8a662dba308c5f526bd17060328c910c2217043fd841d083e3dea3fdc06500c632dc20d8cba8b83019403186111922102c2e087fb19464f1c91047fb8816107c0328e77278e3bea2e0cf570c2232442e084130832107c3fd80651132122c7ad489980ca3dda3fdc40b083e106403280cd017613d47bb45c19eae1844648840b019a02ec01180130b8213d49ec88988b831704308806500c6467c631818d1eae32442bc87fb196a122c7a9519f80c618440328c912442018c032840b233e3d4a7abc5c300ca018c3088f5724434fd465a4f579922184473bc0650832107c7bb489980ca4fe420984191ead18462e08149113218442e08c91028e102c031940b097e4f1c9f2841119c52266910840b0c2239dc64885c127a6052428a802300260f8c44c938b0d5a151a44cc06700c64f9444c85f31a224f1c66c53e580c636049e38ceea7a7051c2e052218b82051c91052658e4a4e42910c6111922145420c840b0046004c1ef80c9017615c42bc81f127a547c6327860c9dcb158c0be4ebba6764d4c9104eb58a121a8a308c5c1029217040a586109acb0e1c2da875f8f56) (ReplayFast.packedGroup 6 0x2c2239fc65f254e542406a44818e7e12025b6c4ad0b3115562aa81970aee2db23e7d2f50f9d2e461af864129792d0e17093be966314f44f44b2f965e162459f4ad98a7a4bf2550d425298e1662521c08926c9201e5ee955b17cd1556a1181970aaa15b452494771452286c52192a10f161e4c6f784550af227ea2aac5552846065c185833115b22a84190816102e2049c0c9859707260d54598880728ee1b043f28793267a2d52403c80717552cc65e48b9128ee4c4a562cf9f0d812a8608886ed00561e6618994ea8aab15b40cb85792846165c5508ac50aaa2924a3b89fb148611547d08c57292629122aac197284615b42bc859715422b145a1947716621e642aa8ba48f3311546f787990fd65072598c55516612d0e5a18bef175611542bf81df24852b165e48b9128ee077c29993b90b5d2a865638acd15422ac422a947718ae535c238925b08e612d41d994571589490e299924324811e3e09383208aab4a842c1878b0f1e1e4c3f5933d0aaa1b02a7bc3330d653e9e7d385ae972b160c2c28b94a9bb4cfc12f5257a4ae53aaa66c3350725531e95784bb2849530e184825ea97704f42bf933d29e614a2272c4b30b31135e26b84e4a9531e5c312543b805e1422a11ce8d032e500e2bb8a0aa68311542404ff58a7a282a746c333260d39c609e8b5498bb15fc2d74c558afe53dc99e4b858d2a09542254ad986160cc456c4ae58d621abc2f185e50882531a3aec5370a662b920cbc56d032d0e1e34c86b0844b1b8c3ae41978af208945c2954f2a022e142bb8a09170a15dc5078b852a9e08941c392fd299a15dc5038827139a20ac4fb845503be30bca6180fd032e4c44a5d8c4581a213d25c2c30b2876066ca9d43878aee08941c3954f14125404507953d140e27344b889f714220b8422a84c918aa31145b8d20501fe034c1844b5d8b9a500a596c0d305aa42121c3c387061615dc5ae8b6e870f0e1c2bb8b7116d1045608a86ec870f0e1c2bb8b71170d2a969dc85ac870f0c2c1bb83868f770cc49834387861615dc1c38b5d132d1df607e81f70b4f034427c4387954a0c2c11b95430aee2d745538b2b113a0b840ef84550b4e08bc2f383b7070e1df43dd4aa5861615dc5ae8b8a917f53cc9204225844a22fc2bb8b86917f15dc5b88a0e844b2a941128b852a9e22fc5964b858aee2dc45034aa5954a08945c2954f119e2cb25c2c57716e22822552c5790aee2a945c7857716e22852552c2250aee2a94aa7889d16592a962c1857716e227dc5528455299a165c62b4b7186162d72596c30b2a8608dc2d394bb0bc62cb42f24b6b896611c25aec333130d2cb60b79340965308bc2f34aed817a0f9a573c4a908e108962bc82248aab05841aa93ec844b08942bb855516dd2b6694a831e8aab15dc112954f0616551c0b08b8f16d22e1c5788b2b0b06115426287fb0aa92a964fb8a07141e11545c242258af208942bb8b290aee08945968b2715b2160c29b85970a863172112c5770b2e150c1128b5316e22d7c57485890a6a3172112c4770aee39c4185954702de0584aa18aa5044a131429b8ae72a7e11545ab4ae78a6e1554a9f8b5116b9089623b8aef15e621e422a858329ae2bb43538224954b15dcab78e7106162a945b28ae716d6077c26285370b6a1e943d187c324963fd4a118b62846f049411b8322844b066c74683230d4617441124e719412281c50789e3142a115426294dd295239c2ab7c5770af255b44fb8a07141e1154ab194dcaadb0cc4a2c556b8b0a5172ab1c6a71e4a4fecab186b0aad315f41aa9424aacf36442f155658c824f7aab1c0590b9a0f7c1d182490c1d558634d86b0a8471a9c2bb942287cf0d441f3834caabf0b84343555d87aa179a3d8c7b10f9d556e31f8bdeaab30b241a555578182167aaaac6410d7954761b4951caaa712cc237555184ce189aaa7c577142552eea1d94bb06220c4c6c8554d8cba13743464e718b0639c46f75547aa8e4a54a758019005e0f7c2f3554b803200bc1ef5549846217aa2d3c5d30ba2169aaa3c69f0ba653aaaa2c085003a54aa143d525069500860108215050e03523fdc7fb16b5550e042802729d555062e885e293c3132426589e0a87753aca1d8350aa031a941b49513255e12ec2cc80c32a01542e262950aaa7f4cf42bf8e70aa7b11c425984b5295d54ee1178322aa7318fc31345558b5a51242aa55378c2a2932a9ac60f0c12090c33a55338a6e14cc4f25531aa6228cc2bf8a24aa6316142c18a169fa711547e9552f8726094c1ca552d89f2112a914c5830c961154914552b869a0d3c0439524aa530214043834e8b5712ec93645a7aa4a00c40b794ea8b4b16948ee85ab204916962d385a52041549e81191db0b524782a92c311062600c2a8ec34f069a021c34d951ca917522ca89552386d20e4aa90c2e10705547e1648290aa03072ca80551d86d24aa41a782d50d9d546e2cc951989761b3aa8bc0d30b3154561a587350d45544e1b486d0aa230e942374fa188aa3e82a87c57f2541543612486b0aa1715fc73892409feb192c7fa86beaa1307a41ca550788aa535aa5dc5e3297617aaa82c60f0c16540e25c8400aa03033c0e892a89fa716247e98550a9ff092c30654fd87ae3c92322c6450eba0e0a3bec77d0eb153ee2e685e6a9f3161495d54f78f2a1e3495054f5874a)) (q (ReplayFast.packedGroup 6 0x249aa93c5a52a4d59160248130ac8703d40fb5641a5ee1bb405e801700ed4d8625883ab07d5002e2f893610e561d5430c400980120fcc005800f0fbd58fe2c2891b83be076448d5265a4ca2b0c0ec8924a4cb077c0eb89528db31b64932537386ca506c9b98390ac7b038c78b806e931f263c4b7563b892e1342b1cc0590471263e4c9898f2c6f0ccc1179635aac20c7ab19c60d087a098ab18c30b0d4558be259846cac5b070cb15c0f503e157062f1959b09065702a23d4470ca618cab14c30327f61a5434785e50bd612bc2e7867913420b6412f804d088601dab13c27904b9589617e8394ac47016473a53f58bea17c48cb537185724fd2360cf890d814d16145827d032d026e1d0849f00c202040d98707268a1de498186f508b24cec0b1809aa6c7016c9b15291a6e212d431782ff052141ee1d5929120f617541f55621893e0e841f8561f85260a3c1098632a5bb18bc96e561da00a3ff42928ee8ac171984b05561b8b9e18d2b0cc6510d1d585e3288634ac2b42f4193917a908f585442392fd108158564208825104f14f4413487d8ad221f2b09c1f703be01a40328ef70a4a40dab08c5d50f95211e41688351082211c2c286d69df305240a98ef8a7ab3e2499553bd906a21bc36b86a510e616144314611894a07f4308505d9e824f546a14f518b8221ea78ac835108220b436b86a50b0a211a788c41323f9233e2e0887b0b0a221a463c06900ce01947a88f0d0bea3d1a452c149028e33ba41ac835119d225e2b4859891034174037483580d2019c03286d7106a220445293bd1e22147c78a853d112d20d69de8835066601a40328f431e7217cc46988c686570d5c195560f8ca21ef2b06c2fd0d1d582e03480670c1956ee1e88f2496bb15f4add409981ba026209cc05d027125863538b5c8c2317d44b08610ac13015c94b812cac0f1a9436682db2849581611593faac07012403b466d8d5219b436756018bc6538c6c855ff80ae0f7aafec0fd264d57ee38590ba9893197462455f9859e463aafbc36d06d6035272cc5cd1cb151162c186c0813b0274a2255f5817e030433a55f3819e034433a46138c6a1c3430950f9aa9e08bc2f2869f0646049c2bc90f8a7433d649d055f1a46e485420f8d82abdf09643e355ed85e2196c34955eb8d321a6c08d43d987b25522aa2c0c3018a0decaa240ed81da02a2af4c5d10796178a388c0dd0e21579e2f585e50ba20f7a94dc0d92535579605c9594abc70f6caa455e18186167aaefc6030d45577625484f4abb73cfc75081491a815766327865b052d575e05f9442abab015c09855b1ab622b5aae8c1c3034d51c62e985e4a7af00c40b7952aa7974f2c66f93d7191944ee92586c0a20f193c31a50f9aba217442f250f18e1a5382830c085010e0d4244ad0f1112a418283bd471051d41ae883913b053a38427a9cdb921e637c415090629ceb022473a4e058b3a3d4c6fbc1d1069937966f290f91c0a0a7c83b4de59bca0a6c1508df69bcb379414e906aaba7427c71c82a122d157462f285eb0d3e08dc1ef42c985920b3c31a55cfa2b218d2ae0d5c10f015736164828eab97510c33c4c45817a3112ae4c9a10d1d571e02c85e29873010461c55c5840a0a52ae1c30b064157062e78ee32b5956fe0e481829ceb0e940184e4d88e617441d285e8993332dc73a8c99029a393265bd5bd196e054c77b55bd828e052467555bb89423a12adcc2d3052d0ec61d8846cab6f53b45cb8585178555e6350869f2af1508e05e9422ab6b0b6c33c55b3a0a236140a68f7aab47568c4da55b186ae2a42ad7c359070956b62e787bd0c720814acd55aba7ce4ccc34955a9a88e11c2acac6952b2a1a3aac5d58b1d55563e1af958eab4f0e8c98a55a5852a566c3de55a397fe09b454855a1a4364fcc919559f882e10c469d559d8bca1a7c18f559b8c72195414755998bca1a7c2e885d30646565e08f8030a62b0c3418780309353014c98a49a1817e030433c499d935226842bf899cab2b12bc27a5593895a13d2ac8c2d90489563e1b08a6696bf13142da4b5196a22d7a546ce0306460c340184a89951a192c544558bab163d2a1c0d17b22760e0480a558d9a6e3a5c0a9900a96bf2d4c2c48b5eab1705246a855898d561a8a52fc36114bd1b0e1ac833d266a1b0a5a6cb23098a2d32ac3c10d021e1a8aac2c36122f9560e2e7942a936f0d844db4a01940213144f8542f8d8e1a8a83ac56d0af20a142e786390c6a12d4a17846c86cb0d9483a42fb813a0bec157558180a202a2abfc0130046018c03483e508995206a408bb296af12dc2274aef96ae14d457754f396b614d4578529f88aa162494f94f30aa155f62b9819683cb07940c983e6aaf702fc05e837aaaf30ed4a92557787461012521c4b5148555d6131911f04b955ce275844ea53f162494f5571865e38baab7c13d1e7d556e166837aaa8f4bd418f543f8c7e50faaa1c2e1297954fe1988392aa7b4e8c35f550986be540696893dea9af1a9ca5645538b12154c35e5423818216823cbc36f0cbe1b3a276c79709d94d962c1855328394c4e9538398a33f175c8cf528982e20d32294c13d283a4a2429441978aee065a97ac21f045a00c27cfc37b05b60b5c30641978aaa065c5bc4ebb8cae4b1434790670d1937be15b8eba97df195ca584bdd860a13bc3494ba58a7a) (q (ReplayFast.packedGroup 6 0xfdc68b85ef11a90f861f083f78be623521f0c02501860314013824507c2050465243e1818a009c12280891a1e0e8424f808318d6021466080871a061ae403080c7018601e408381b307c234543658d0905820cec45485231a260fdc2cc854d02d61c4c97187790e06117406e80df0c42341409f8d1087ef16f42df8d1119b2037c0c4909887c3021466081b30112343c1d0849f00520054292854f0b1a1e743cd92ff0ee60fc422c840b082211dc1f08d0a837303140138245018600940dc86a511d2050445885f30bde329468b85250d8a34520dcc6970d36031401382450186021c0428f5706a6050c0dc82758112021c31c41b991c623c442c85f306c234220a1d269018a009c12280c7010e188433c8143037208642f988eb06c2215a10ccd030c46345a0dccd1b0c46355a0a1c0c5004e09140448d4d19660c9c687400d801a20e40618f9f27fe2372046c51907c500f695e83e4801b20e42f696a900c202240418079005200540438085043249a443b81430db600f46508c63194e32e4659854f0582128c1d081b9196a00343ec845d08b232f4310847708fa5a9c657844107c10036160854f06761ddc3ba877926a64b8c383932102d2023400682748373018406f930082875ac406380c3011f159c2cf403d8d4e234c93488770bda020c0128087010a023c63f8cd31a4e0cec160803d0ed64c0c385902b217634040c2818b24f2326a01ec0891aee0e8424f808519a6020c63f8061018e030c05c8029002a0fdc1f985230816104420b95f11ac235fc1f083e308ee1f8428c84fb193633e401e81f70fba33b2047c1b90d4e17b40448029002a021c04284a30a4a023c6668d2106760b040a183f707ea0e742058d5b07c615a43f088a6828702240438d21010631e4251806100f21dac97f93030e0240ac06e8cfd04a634ba047c5ed010602143eb876b0e16050c0478c650676041c99041438fae1dbc3b28525094606e404380851986041c2a78d3106c21632047c5ed0fae4bfc25181b900c2031c0628079010a0b04047870101ba037c6628ccf049a1834345814290ef17b4044808300f2021c0428c731a9a331c68d8877195a023c6a94877811235340418c730d4e00a400a813929ae1f8435783e30b7a362c6a4849308fa21da09cc0c72bc1023e0d981070742127c292854f0fae48243b5870b0ee64c840b3845904e209cc0478091027136e6158830884335ad441c88f90bda0864b544cf9aa525a3210ccddf10e20d7c0448d4d0742127c0438d1b010631cc9348cad027a0fdc3b587710dbe4b549738d090492093467c8db9007e07fc10c56b5907223e4b59937b10e15ace1af8d36a6f754a438f87f890732374983833310713b2604380851d9134c604380851986329c69387d726f64c8263dc0c3010634c463791d301d64c4463d4d3181ba037c06d8d312622337267acc6d19ea0a8468c56778d521754b3b56b1818e030c2d056af8676352ab56c567118211542b88890ad53030c01281412d5222a2b55cd710be23432b54c13d19615a9e06380c525fa1bfc33c56a5ad3a021c68f80891ace35c431188ef28c2238ab51c02f005a0c52a77c6a929dd5a86b508281050d5a8601881792a555a7e2e7802d050a0c4c3e582e906a212d40bc846cad3b021c04482e8ad370a14711969985625a5e07880a6ab5f089c155553d86b254f4ad75695827a0d7cb49c32d07055a4625a8718ad1f03d488f568d8f421fe2b45ca2109962792b44c1fd05724e42246c48d0ded5a1e01483eaad0b197c347568389de1a52b40c5d50c6959fe328868d01da1a3aa8ad0c11e860c9c8bf549b837e4dbaa45c32f29810d260e281bf291504061a481012a29491e1ab92470706099ca4d567dab0e00c2b3dc6610baa1aa4305567986d20e42b3bc6610c11446e00c911aaceb013c056496192c252baafcc4bb2bf159ce19b825c9bef072c6fb543f8c2a50fab38c05b00ba0184658566f86a20c64189813081db52bc83392ae808f011c0764f0380a23c0aa07c361067948ae32086269dcb0a141a7834b0d3e045c7728638a20f12ecb344dbb8baa441a0c6c18d2cde36ea906c64f06c506360c68dba9b6f06340c38db6a16f45d42f990b695a30ae4004c5f300112996568836114c9482e252940ea1c7036403750e18cde19cc25d86d09f170b5414b4e6d8956101a373d24706ae1b9a72fd3a3116939566e790e1241617d49154dcf9b9e43542f790e29b9f17cc2f8920c9b7f36fc0c581871b9d36fe6df818d1f15366672f8d989b1f39546c74e5d9cba06247364e5f9cde062472f4e559caa06247324dbb9b96061c6dd566f83163e1a6cfce791b3e0624731566d831a062c7cb566b863a0e62b34c2db0ce922ae4558159029a3cfab33c02907c14e262e79388accb561c095538985924e22b31c211051d5986259856321b5597e25990daacbb0534728565b8a9a05f2b27c3a907c13b86108872c99a3593c668814d1dc1596607f84f6acaf04f4457565586621ada266c5f30999594e16187628e4710d439156518742127c1f9564f82b2053c650564d817a034427b551189525442b24c0172c9138f60e792f6990b38f40a68c848db30afc36c564b827a2cd2b24c02d07c12536017802d062a4a8a3f1c6230fc5247e4a681df123d591e07a81c103ed249e49889290b06) (ReplayFast.packedGroup 6 0x9400a808506f61c1c129812b03de1ccc43487ff1dfa075c64347338106021c042881d0eca17cc68f8cfb0e66324a3b2c083010e02146818cf319121cce14f8efd0fe51c1e0068091037203140138245260e23a468385f31a751b0e006809104e206e40438085011e1fe43ba86c306a109c6006809103725a7406380c50186020c043808528be50ac17c869f0d2e19cc1a883730d9e08643fe88688373020c04380850372517ca1582590d3e1a5c1a8873283730314013824504aa09640dc96371d92216c474876f0ff21c1c43841b98372179434f869704e21cce35880c501860dcc013824510e2216c474870786ae42da138c0c50186021c042835304e20dea0dcc087010a1fe41a895611089024600680c50186021c04280910fba3b240dc870706d23d5c34d92bf10891c1e3ee8ec9018a030c1bd876510891c0e7c68e0a85bf37046cc41b9801a02443ee8ec9108a00343bb809103721f7438183690e0e0ce40628027048a5a74061808900f20094043808525fa050463d87ef102a205c16f8d2d1a5e34646628d051952127c15f820103661f7a16fd671001a5a740448079010e021416f829d05c21ccc6618d21194e185c0d9849f297d205e044808300f2021c0428c6d18f231dc6328c6f18d6318c100849f03664dd23f7c083102e1fbc40ecc770be631aa40bcd2d0be634123f7d671018e03140448079010e021439985ef0be6340c6878cc1194a345c14e82b7093e06cc339867b25951cceb388089010e02146b38d1f1996343465882bf04020a740d98107102e4cec6f7873308ae4b8c0b547dd810650a43b7470781223b24381836910451c0e0dc8091018a030c043808506f63d5c361c2190d364afc47441b9812200343bb81b90edd09ce06280c3010e02149c386db0d523d5a138d307108906e676487d91089026e67a809b18d20a6c637409b853a0a7c67b4091801a5a74044808300f2021c04286c303721c1c3f788ef10e254a4934885b0fba0d5c6638d1b18e635346948cad04e209b413980dd093e0e840d9810701361c0c96d845525c602440b3479b90e203140438027010a23a4122879b10131f741ab85f31a111c1e00681b90e0e1f640628027048a202460285f318052026a94885684330314006969d018e19e4013824504325aaa3fec0c5018e19e447288eb11c619041af8d568e0f00340dc83390e0e1f743ec8143801a5a740a1821911c51f7604380851a3e5abc66542198be608623ecc5cd0d4e183ca8693fa8e0f4abca12930725fa1a94b4e80c7018a02e4b1b87d904924e1c33986950b7a1c1c1f084f48fb30314013858d84be4fec12241b98b1a06e43b2c765260d06e60dc87d92d3a021c3ee83590ffa58dc41f826d187d1ff6b1b877710111f763ee877710391f761ab969d11e2020c043826d1be243cc1509063045e21223ecc1b92a5203140138765260e1ac442e86a706be091485b88568ecb02e400a8764837354a436181b910951e7612b85e483731b0c3bb969d10d6203413680b9002a06e43b2c25700ee3b7c22285ea837321ac06380c5010e4c1c35888750d4e0d840dc88688d87020c0439529055e1fe22c6c0c5004e1634122824b27f516363bb881b011e21c4b4e88ef010e1d9447485cd0b1a1834307926910b618f4354835704da23e4458910f1e3e1494361479b869e216a3bbc083010e399a047cddf26f50036006808f11b91d96438876506ae54a442d47658106021c85b82570ec91dd61b482f50ff11dbe06280c30ff20dca3b2c2ad1ea6206a36dc69b27f11636043808506a65004a6f43f7810602140d387fd1b7a2152047c08f018e031405c801500ee0fdc1998e8d0d621adc34d86a70772111c33c869304aa0c7a1fbc08f002a02e403b80c707ee4c1c35886b70d4e0ee4223934e87ef023c0128259066a0fdc2c685772c89163600a80b900ee030c0418085034e4e3cb2143f7811e005405c8077004a04ac415853d257a1a641dc851d2d4e110ca0a408f8172005404792fd07ee4c1a19dc56725f5023e06380c30676023cb58433b804a030c2c68141018a009c3538245077219bc04280870d363d5c1a986990112020c2b286db0d6e096412b8333055a0cec2b887651caa222c46b8455116d1d960628027048a022404388b910ae22344718f2310290cee0448699010a15941dc86a706761c1e2ba882a8db7022434c80850aca031401386a7048a021c061869b1eae0ee405c80150d5a4dec36d926300ed1b6e19d8083004a005404380270aea15e436d8255055e08e409683208db7031405c8083010e36e412e433b8cde0cea2c6c6b10d5e02e400a83f7866601dc1f0c53d10550cee19d888b01120f8447a88cb11da48a445e43e191c2231446b8fa1116d0cee47288c911c623ac45c8fa1111906e633c864b222d003600696a9018a030c0dc83e1043217cc474833b07ee238c2c69529257e0dea2c6c0c501860df40a143f78112021c31b433b91d603140138245018e030c044808300f2021c042863d0cee19e4310827500da1a7c24f8f5719f20d4c434885706be54f46398cc71a3606ac06d82bf282d08660628027048a031c0618087010a340c66082190cee19e413a869f1eae342467c83530676212c1af885c8433031401382450112343c04382191a2e17bc31b88e287c30314013824507c2)))) (q (q (ReplayFast.packedGroup 6 0x154e54f8a9514ba246454b81630aa5212e42486af0d3605a434686530c7a1a5416e857d1016167c6fb8a9315e61ff635e884b0ffa1fb2425d3c114b921262db88399016165c418c5690a85208e0ef94730b5d203607b845d809a01da0b4c68d0d2a193c1f6845d02d21454346864f07da1a5422e85b70a8505a6346864f07da05a44068d8b103a47f42098d80903b10642068d62901b1a54346864f07da05a412c880d235210348c5480d8822105c8c3445dabde1ada0b4c169101a1a3432993430d2a11743e38d6f276e208c40e94b490470054014969d04e60f8a40ec16908ba35bc0e781c527b511760b4869504b2465a0b4c69508ba05a240bc423241d117607b807704b201348c18423232105a6406868d0ca64d0c34a800d231e202c3e3881d1ad2339421181691ab106ae77183dc82d3188428a85b7102e359c24b85970a9a15b42b5855b07ba332c3c082e903560164996915907be31dc19c839b0312117496c8168903b2034346865326861a54006918f10164edc21890350a2a16dc40e859d039e05347af481d8ada15ac94b83dd0f0201640a9812d1d71205e24385592cbd20561108780902735fc20f9210901b1704406856f10f1203640586d7119e20d2405d2fd25161944b3f94af0d1a15f42de86d690133e6493547ff860609923fec76126711d3e26485b48e67020c0438e6a84eb1e8483081970d3e09d219dc015004e0cea047c0c501860df4047401d9cbe5072006c00d003a42aa1f0c569004a00542b6812c84d33b243fc401d801a0074402818b8aee227a00ec00d003a09a4477401d801a007446881d9018602e40c281f10106021c042818b1f062114764885b04da39ac40d418b82c6062c42d433b85f208e2135c45529521542134c269001b0034063802907d600340638029080215841f086fe80f30a7c14e8e7c803b00340638029003a1004a6b83ea803b003403c801d04d6206c399874f0ffa00a400a833b2a891ff62b88891010e36ec477885b04da159c46084550676216c43880c50186022404388f906f20d64888474f80520c0c34984eb1f911cce00e80790cae15c444880871b7623bc47c80c70186022445885671182168422a858918ad1c1e17c868e8677031c01486570d1a13ac200401d803a09a6b4e88dc803b23bc00e8573100a159c460833b06aa54a4b568268867715cc402818b10b6058c19f96ad0e9e155a134c089010a216c6ef81631f590076438801d00520054042826906760d5ca95885a867723cc43880c5017209ac40d830905c2310a135c845109e2372134c0c501860dcc0c5cec9108901e600680c72d0d003613487071d9203140618027048a08641b9800d10b6212c42b8333260e21741af90b6801b1c1c10c8269001a01ac03c8871031621a210ccec9109901e613480c5004e09143838ec924d2003403580c306fe0dcc135818b06ae086403c85f30e663d1a10cc707045e23720c5c0c501863b241b98027048a031c0448087010a0ccc9838261256a089c3bb86b107720cec2d086791caa062c922854f0432204a135c0c501861c1c764837f06e609a40138245001a01ac474833306ae09841358227102a09b447183b90d6109a638382690ac30ccc469426b8106021c2b042698bda1c1c764800d0106021c42d82690c1a533c13587f910361dbc43883570fee23bc13685618ac237c23fbc089010e4cc22b0c03501b2022404391110ac2443a135c083010e089c09a824d055909a600687071d92020c0438e6b24d2216c02d80c5017202240418087010a1fe440d876f10e20d5c3fb88f306120b847d290f3227e37fc8a08f2904d609a424f83a101b200d444c47f78c7a021c6dd865711de23e4136940f266a4f7a3f9c0350c3e438c3f7c7550de11f7674986368e0f003438388448f37402c0a68f348eeb052474b4733827a22c2383c7330e0e1dd40618025028202e400a8085025607bc035879b0292054c76b479b990a394a3bbcfb70be63e72383c7070eeb4b9439980c301724de23b2c41f276d1c1e39980c3017207bc3834733818a030c0438085257e023c34d86a51ead1c1e06380c5018602e4399882b25e215a43b2853d04e602240a481531df23bcc778854f0e0d1d960358157196d1cce00a802502561fdc0618083004a02140a08831027a3632383c41f10fd1b0e2e1869480f3016c044808300f2021c04290a71f3a37ac8638f0d218a41640ff80d9006a041c20f83a1110109ce06380c30ad214ec2cc4271893e4c6a10cc85104da22ea0c5c18b0be217bc85441b9a4a61a520c5d1250be642ba0a1c5f31ae102460c58dc6801b00340488143037209549fd41b98b9a50ac10c827103724fec123827284e31734b4e80c7018a030c04380852a520da47ab869b060654d210cc5cd043250ac3fc42198b9a03140618373285606e606280b906124fec45982530fb221c4b5988f882870244006969d018a020c0438027048a06e413886c30e661dbc0a1870704a6086440e87650eea0a7c405880910191dd667d85f319e51d9668f85f31a0508663b7808710ae21a4471881504da0d5c68d414384e21ccc3b7800d012206e4b4e80c7018a19e410c81432d491cce00680910d8606e404380850e661e6c1a9869b0d3e52e2399c00d0172031413880910d865a74abe8ec90372009c12280c30106) (q (ReplayFast.packedGroup 6 0x2fec600863f17fd1e6e3cd8d369cfb406c7a2814d1a8d29962578a649cd7192c2fc4da78cc20d8a6cbc54509d6151a5a9c22b27f61e049c994988f170ccc3c54ae98c7218cc16a86768f9f1f3c342475d8eba2ba429a8b52911714646cb408d80ae0232045c08b1116369a733c0fb03ed397eb518dec9cab0a3410a4e5380ae146494b81309c8705c4a754e3f9fb63c2c0a68d069c0f0b5c1224dff83920dea36cc2010db11f561988dfe831f058c0eb8357031e1f5419f4717831e1c5c62e4dff863e1a6c3594dfb827a305a276c45509d91896123868e89db13b43124da59b4a1b426f7c3691b4a544a6f5c7370c71379e22283dc9b8f0c041cc4dc1829a053c63e4dbd8d52163c33586cc9b730f3c2f54da587260e44afc86ce9b3b01a4ad34d9b9aba11ec6ad4d999b5a3d526cbc05728da0f8a045c08b11163bfc1508f1a9b27022c14e88949b1b37b42004d7b803200ac0964c6d85ae449a617c0bf226d2f8e015802f2a9639241f14bcd824a047c8cf4bc58ae604ba5d2c0ef0155124e2b5847509252e8e07a90fe973348943684b499f9e371c14f8fd6953f0d5c1b08a9e951b12a423648f5858623d2138c08104e11d3605c80c303e90cf6313874d06792a069c995b5069524c61198a8c9073042c0be47a5a07e11f46ea41bf821606fc0be479381de16ce02780a68a5715a42ba8b490a562cdc2d98455173116ce2958bbb0aea14ac59b89310ad2145c2b7853d17462c04262852f0b662894198878baac20c822d9cba303b207cc5578d65186230bc16e95a909e514ae49885750ad215bc297852b16762cfc2bf81d925421e343d38c5c8a5715bc2b48b49126214ac2d984550f261e2c5f447938a7a2c443c5c57f03b2490a2d9cba517a514ae5a489310ad2145c2ba856f0a5e102c5e685490a562f145e584c503b20fbc09e8a330f16311473692f70b663bc23c5c78b066207cc618478b86423cf4314c30f0dd916ce94288388a5711542d9857f17be0fbc3c9855702c2058c540813d0a561e2c3e1862904ce0d441858a3e8f2b37b4202479387de1e543c6813d0a5516ce97787950f261e343d292b717be13140ec85b2979b2d2449885150ad215bc2978f2517b213140ec8bc908aa15fca259240969324c42ba85690ade14bc5f18b49179a2ffc29e8b1f176a13140ec857f277524e61198c6c9263259c4b58575127215a44a484550ade254c297853d1262542c4a14c6d98da3b7419143178d620c5c3514d71a4ca07cc80a4d4da62a1a8a698c5831f4d1546a2485509a4f5a2c50c44898c720ac425a84889a3756dc5f44d0996264f1c5f84d01805e0a3c14a82d51cfd33f60e888b299f70a141584cf98f0201649ab4cf7845251ba67ac1251599337e32886ce99a70bc4b424ccdac02538c69e8d912a91332e3279610998f0bf434a4cc58caa35ea661cedd06ed32e62e6955c996f193ca584cb585ee097a658c02d003604aa657c9b3134e13244c94ca18afe490a62bcc571c0e379c14d8dfa990b3cf474f81491a7d31fe63f92330cfe459263fc67d0d0245ba5e8c57f17712efe5c98585177d2f065e08b9517a113960e584e498f7576c63d8e4302ae32aa63dc15102963232639c8c9084a35aa240c45509024bba455c7bd2c9e18ca03fc2bf00fd229e45588a698db0f2c1ed851b151931ae187811f1d8931a631f86150d093196136940e98c707442cf4779850a18e2231c4630c711c4e0df90772b86042ca7246bdab6e1af237cc2db2339126e09793ca88b301249e640978936037c23d854f02ce1c4c97187790df21164003809698af315c87e829f20f1315e150829d20d9310e0e495d0980b0b3c345830895e719bc33b84b50c712b36185832290d700ec212886a9553173c2f44a7b81fe29ea54bc62f1f150b2e1658244952b034c1224a9388ea15ac23745ff8bfe181c3514a8b8bfa577a542c6cd0d2e18ca53dc2cf264d29e600d807694cb1a2c27d4a63805a1bb24c0c211052d25f621d8e6c87eb14941fa48f581ca4d8a478c4b907d523b607d915a91d70b64474c4b90ce5239603180f701a9238e0d782bb0ec52386951904291bb00e4072806e91a323441f948d78be64e4246ac4b50c5e157423848d1a9961862467c0b109a101fe03f94169197120ca88469181aa31249e884ad0d2123264648d5f083247e2464c40d082635f2462c2f92b5d06360c68d92917b29941ab8a8a91772b341ab8a8491730d7c1b08a62916f0d7c53248b192fa0d7c1ab8980915319c413248a7a02a337c0a88eea9133563cad8488d82a2055c0ac8e3e9117222c14f829b1b51222e6d2829d1e01220630284b905b2502c1f5487fa74a34e243ccd971d6121de43b8ec108fa367243bc47f08f2366a435c0e526a221aa43ac02f041e17941f2413380ae04ca435c4792c750cee19d82b090d305dc9f6485986a207241a548398b8e49f22a9c80b02d216e42a988390d5d215e20f87f290ab3bec9da8fea82f7077ca844117822e05ea428c0f92c05213653c83571551212e53d8357155d21260eb95088ffb0b243bbc6550d1d154e256927b0b3e15ac622416990921abc0b485690ade49ea0b4c8491e921a54346864f10921adc357824d0d3605a41f686530c7a0b742be880b26ba212c2b385730b42072c6fb85530ffa2c64538893116120d5c0b187771f79) (ReplayFast.packedGroup 6 0x21b606580c9260e0dec42f930700d2019c2e0888706be21b435886a7216e220a437c0cd019601a403386a7016d21b603380652a2921862a488a690bf217c437886124c64ef4358486787a24962432c63f0d09218e1e8935690c32184439885f10de1a9419994ad108d218643091ed10c52186430886d10de19ec35c885f019a032c034806729ae14fc43386770c86486487585f324752186297885f00d2018c226886507a22182436c86310da47b4437885f09d6018c29f8fa4a3db20d42c286d710dd37be1b495291bdd3c46afb8da4903b20746c08f11242547665fc91eaa33b18cc31c82d52cc520769b4881d1add463e3308960a2df38f497c9424a2cb0b9c3de452daad214b28b1c6af0d2e179a8a0c6971cc144fe8f591d90c46445289ec5d3040617923e6c47b0f99254e80c8f43029a35124a2c945127e16244a951378cfa1a0c8b65133810a50ca853d531214e289a892d1251c1e03ac6fe512581ba037c89c41838ada069c0cb8182a22f10e4abb4ddd85363772886d10d00ed4446366837ca21b030420048178822205a883d201242e10349174ff9a0321a0c7fc4fb381d63eca6e1c07b0102370a2afc55f09660ec27d9c0e91ff9384e80b8e1303123eca1bcc0c31d920de287ec3fb299d3db67b68ee901ba368a7b6c0e701b636a27b4cf691eba12847b14f698946127c7b64dad8d4614162838505006136666d68d991b5e11fc7b450e58d9e1682871d057207617d47f546f789221bda863c779096a1f2a85dc519025d42be24c8ad0a15716f427947758eea34da037c06f161200dc60450a9850a0aba7c6c1790a0e046a1a2c1fd11ad045e0e48345022d000615c80e3000258f278bc0e31e2e12727afc0d9241513ee05e80d109f5245e7c68f5f122d429e51f858914314296a6a8bd89603160c2bf8b00a1330da41a5507b836206ec77d507980c60124b3e5077ab860dd203cc079181141b6918867f22c5418e36795f90da141660d3856d2b7d3a5e2998b0e97f32fe474b504d81c203646e84235846a088c6c85043850a586a815d2d12869407e57f85371741402e28f85211e8d3f6e34d869f0c153f5e0b184ec9bb7030406881ee8e8f12d486d428385060852394c163067f0d5c3a3833e8133026497687289b8b0f3c9ab4a7186be29c20c3d66d1bb6061c6e24fcf802a599a7e6d2510c653ef611582f90bd61a5424682b29c8b323c0a88e449f6f053c6414fad83c20ab211ac5e31a7a08d42f54fa78446559a7d2c069089e217a7c6cf5f27093dce68491ae843b087411480309ebf0d5c1b0892482674a5c0994f1b881601ba4e4c35713910cfe1ab833e9cf339e44528efa9df33be4800867f20993be6341867d20113aee8bc91330d024602702c2c3058242926e4c91903be24a245dc279048a0b64b0d48b9917222ea6b2c69b0d422602293c52725dd12062bf84c509012f4eadb8bd2998754a49544c7381fa3c6a295c5770a5530161178cc287eb128c1fa481d882e2072528c1c5278928e6258907a916729444594711819e28e20dac1b50e21237621888dc94cb03fc5324ba380c62e8a475c60511d52d7e07f8c0484eb15cc13a4b2d8d96441a584c03521c52c0e25a92dc8f27067c3c94af5888e21420dfc193037d1236079848c80430c440104a5589663812529c0dd203d29468728eba94730dac5964a2d8ace536250fc0171b9127fe0a595bc93df2bd458485851605158e454826289cb158c27249d98ad204ba487c43d10a1232615c88d68c9b0154095857721bd071e16a862f0e61025606e81c7012906f60de86bb0c99107648788c9083a10542078d5c921f243c4ec8429084235a24ecd1ed085e3562487cc7323dd20fe34b869f0f291e367cb8fcd02b2335204ec09d14a515560ed8d648a5316149e1409d941e287c77c8a39013a15fc2b48a2c813b20fc4ff8555013a276477c8a390a52243c0ed8a51257a27bc9dc8b5e8a53287c41f89ff0aaa15b429489ef1df228e404e89d903be2d7c3d3878d2a1e28b2294c555013a276477c8a390a7a4bf450f8a552a6214a27abc35725613d4e2ba854294a302744ec8ef914721a9452a89c38b0a3d5a04eca1f1df228e441f89ff013a15fc5168569141d027677c8a39013a294426485550b5a1e9c3c692a1143d20fe2b58ef91472287c516857f0a664a842bc878d121e1e9c95d483d827a3dca17dc30103d20e6204ec2fb14aa3adc31e8ef9147202744878a1f1f1a1614a3e94c88d230c1cb4145559f1a287a04ecef91472027450f857f0ada28b217dd2c114a5027650f8a530aaa3e3477c8a39107a20fc4e18f5305fa0dac1b4836d0d4a1a4404e92df05f5270e77c8197138628e495f86a514aa1cfe09e8f5e8aab4d6c0f18ef9147220f441f8a531f4a155409e89c31ebe295495794c70e7d3e960f18f8d1df228e42b68aa11ea73d4c52a4f9f8d4e4fec12493869f3b11440a2844e9f1b3be42998a389f0707149d64f5f86c24f527abc1db00393d4eb068cc70c7a12fc9fb4f29897619d2344c6a70b9a4feca86950489fb1afc27e86889e3f190ca844f1b895e1be2780c53b1e913bfe16c82629dfb094c3474ef98ade283a639cc73241d3b7617a94829daf381c13c834a82d305a49a74ec58ae20f7270bd10d1c2e0a7489e4bf99d8a2fe43258bfc9d8b19043218bf69d2f))) (q (ReplayFast.packedGroup 6 0x972770c0f700ed3a5e2bb8aea9ceb5a8c6c64e49859e3bfa6f7c0d10ce537ae6bd832290d30da4a8d95128e270da419787132cf2548c434830103e136b61b48eeb0e25369e2b3871386d24fb429c830b065e59e4a91813505de1c4a6d2c0f10155366e0498dd68027004c8994d9180263c426a6c0131b59141600985049a7b004c6f74d138026418a10ec013043908d60098234999b004c7d34c73802631ca662c0131b4932ae00993829893004c6f54931802624c249cc01312712f8e0098be2979b004c8cf4b2d80262f32584c0131a992a160098cc494f7004c97448e180262382528c0132c4524660098a7a8df3004c37c48f780265a82473c0131a7903b600980ec91bf004c9c4428780260a1a46dc0132bed236600995fc918f004c9b948af80263122450c0132bf1227600992909137004c666488f80264f5a443c0132af1221600995989107004c73a436580260d9243ec0132629135e00984d690f7004c989487380264bd2437c0132a4921b6009952a90bf004c724484780263642420c01321fd20d6009907e905b004c88148278026468a17fc01305fd1c3e009870e8987004c26144d580261352412c01320cd208e0099398903f004c9534819802649c206ac01301a9136e00984da8063004c018480f80264922272c6510f960a1434f8697263e0d4427286cc90070c2c1b88df728491f7e1698cde8edb0a5c7c582d30d9d184e2ea86128e6f3f6c30684b71b190ec6169961f07623b8205dd31f0176585a372c0130ca21a34b0c928b150a18cc833869719bd1b5e17c96188b8300aca1d43cdacee496c6d343b18d320ec42af93668777480c8fb854f1f81089605688ad00a22aa20c1c919104624a209dc0130e6d032e009954681934f84112955e8177176cb1740699d2e407a033c6e50b690196330929c80c7004c0929596803f366c63a40138196004c19a8063003e3d42031c01f0026207c031401f80261adc00f80130a7620d436b857f0a7a170443e401f8026032ca13801f104e3d2200fd427003e004c41a86d70b0a3a34009963711bd018e0098f490195007e009853f003d008e2978f48803f1adc009c06500d2004c1dd80230fbe032c00983bb003e02ec098832f00ce018c43640bb80d20eec06580650eda0bd406480bb0046007c00983cd0276094c40180a907ca15cc3c08182900715e4032413b879a04ea3efc57907c90f361dd9475019601940f583cd1d4e15143ef43cd819601940f5884680d351d40348063089a0eec8758064877715dc032c8410196019475388da858b0b147af4065803e004c09680cb065e02ec3b682f5014a01a403280630b82206440188af28ea04f479c8cab1b5600d458480930dd6223c38e83cd1e6e0e741dd47f18ade151a3efc06900c6113c226848b2afd1db63b6886f108d1db6065806700c60cbc131453986164262270c6730d990d6e2bb854483bb153423640cba3da0774065876d10be032405d806900ce01943ef835b09c214e441a81f7115e077c9d4435ba3da032c1ad876c8fbf0d6c47344e1a3da032c3b6835b11390d7605481a683bb1db441280cb0eda07741adc333104d07763b688db1cb20cda066c2271879032e034806500ce20b440780cd01961aa4b05938b25fa18343b685c110be02ec03188850fe222bc226844f119621cc43d84e114a22cb464c8fe7066e0c7409e8f051e963dac7b08ef703fa0d741ad849f03ba1f7a270c0c9017601940318f7909c24fbc6c1487b90be032405d84e12c2620d2270d2fd00c601a42e08885089e13842b7957e90e714cc41a886f8ade2272065c0690b82217c06580c901760194031886f06f6221447b88af089e0d7c09e8f4b195a402c0ac8f4d14a23bb241dc22f0f0120b640788e7101e1db4199883a819b203c3b6882d019a3e94a3a40cda8ea203c066806900ce018c011844f09c6239c8b6860d08de1a2c06480bb03ee20d440785c110be077c4398533115d21ce03480631fce33ac81b90412006127c9b8482d8b821bfc43d8882901f1db42e0882d25fa203c439888710f73e94199884690e7032c064882d25fa203c1bd876d0b82217c034806700ca3c547d2887b06be04f47868f470be63d3a407c82d25fa203c2f6885f019a032c064867711be23641bd835f2056231c0a7814d1a2520b646d880f80d2018c8f6844d07a222748f6806900c611341e892091136018c034844f089a0f3c05d80cd09f252b434b92fd07a21db4199942b105a02ec06583090bda22844078872a41347b40348063089a0f443b68fa5113a3c5635783331e2947b63b68825a8ea0ccc41250cfa3d6433c2f991d09a27019c03193591a2545b6034806723e1203ea08880e8147028c1594fa580d2018cab94873819a032c03480650d72190c33b887290db08bc130476d8eda3e94436889d22da14e4423516d90da22bc05d806500c6229c7d28069027a3ce479f851f1e8229442275157ac2a3cfa775c30b25111db600f8eeb00261db409d812d00ca018c453886d21d715cc2a2476d819202ec3b64eeb9f4a032405d806500c63bac0fb81ef0a72049c63d4eeb9f4a21b442f806500c6229c29c883503be595c7754fa590da51d2799c6a1064121ce79991570a4645b2436c85f0196032405d806700ca018c983837b10da498c41a81f703be38fc3cd83271dd5) (q (ReplayFast.packedGroup 6 0x36e2828d20f0d293dee7bd92f70e4e59040e08ed39da636140a99050910b08dc442435da5ee044439380bd03820d72788cfbd18d7213c6358234921b075c4864abb87ae17aa490c92103be253a498c84f2bd2088c2f583db1261247648e81d728f62aea44ec2d5113909f6012827c9b870da478848e3804e238a0dbc203036d364e03e8dc297c7068428b812e82030d1c0804489891218d247ac03911e90fde93483f684e3018413848c79d92231a44ec0871139008601380208b0307f42c044cd883e13324a5c2dd1b25238e00c8be290eb039c47141b7803221d204bc1b7012d24e6427893891ef54a447b48dfad3a237a143d529050d247648e81df129524360ef890ca777462c8cb840d23514ee619785cd045e2ca475392fb80ae3e8a7d2c7270dda0c3c1904811865e20040948fa505ea204410592faa76f0ed434c860ea76b2164a6d5203a406486c2098d889acb0acc15882eb052d204609a822704b64cfc03b8811017e35929d6c05707c948c63549230a5f7089c97d8810a65319ac6c8520b83e203d407e920b04c54bbea60830326524bba426c84d14bf0d7c52f5231979a48c21bcc0c506f14e661168057064944ce83188730649402e1b8836f1059140e805927e8a031aa4065832f251e0c84351822d2265032e19786a10a061404065538b95ce112289bc2f504c941b689b906c86ef0ddc9d64fc584824e2a602c64129910dde7538377180a04949cc42a985523f129d6cea706ee30146bd830f108d4ea697b92f903820e4a9ccc3c510f94e2e14082149e0b3c144074cb9846232e29c4c1d90b69444625684af22214e161e8942c9e0b0a0478253839e6a054469b537b888e098a9bcc4af0ce94dce1e885eaa6e30ae4b1e536d8d56561a9b4c37503a707cc0e95367a8ee2ef29b1d3ed283605b49a280d4a6b71a7434f869702364b960e781cd0da133de21e94fe8143028467b4db7889e11441fd83e4917b0be44628279044e4b920bbc177248509f60168017050e21b413e817301a922de45b88bc9b1f0c4c1b8817306a5141e283859502ea1592048c2df0be6363c6db80911f01124e2718db9079e3c4c9bb932d0ba2124a5dfc00d177d4d6611b8bbf845e22125cecbbf0b062e729a9c69f061a0c3c42385e2a6a30c0c9c7479982f21e627c6c3131f194cee181933984ca098c33882d90d1d0f4e1e983c310f94cd699a822d043e4cc299ac31f064a049443e533180c621f41905329860653041cc81c306fa196c12196332bd9129e0eb88b4837b129c0de4fef84da3fba6ffc30b24fe4c9c6ff9294a64f0c2c93f873106954c860678291263537ae1868deaa6370d9ca0d4c738d1e0e4434a8c7307314c5662288d8a627231411382f904f253741595279a4f20aaa051c0a305660284af3530f99a609126accd592b294c0e00692591d4e0ddc6c5c3cb061a418a6acc0f3055d1d963b28d8b1ab2108c6b45301ab3e34fc20f9190a5f74cfc1324bc9a9a62f226fac45504da024c6fa52f5abe60df2978c87315994bbe1be92ed817e090caba52918bc24a42974cddb0b951bde2b986f705614b9e0608308a5cb523c12f44c191e2130436652df859e098a96ed61b05d2199c23652dbab0e04b296cc5cd270e0e8ca8252d1a4fa1a52963c3052d054aee42385e6a573538c1188030a56f02fc06984f8a55b481495684f89263418c49852b3937a0d644e952a9801a211c47385e2a54f194c86d52a191e21a3294ec1d7123d4a4628686a2a513311495c5279a93a0aba938c48d0d2549b600688e711c2178a750cd411d42054c80a43c98062239c1e485e290bf17ac1e4885e89d315fc5ef44d989d2136406a526ba54a561a924c4ad0d194916655825ea48714142b24bbda14a2ef2920c4f524fa03fc1cb5231901e1a8a914c0bd2aad4896327868ca43315bc2b48596a42313fc351520f89ba13bc06a520b95161a4a904d30f089547de14082aaa3db230c22551a3904a1a328cfc5b90d19418e0949062a30b3cf40a68d3ea2db170c346513382462f32881c4f10d2943fe17c938ea1c30ff4306507f8956363226dc4db08a1419e0858180a0c7048c0184cb580ea32d2820c1ed1b8d407e185928f065e402e1168fe7a52a570c7e0c10b02593e9e1b282869f4b0c2c19781349ec3522cab88f5f83864b1c0f84af793de160c2c48af6953f04f49ea46c1827a16243604a718cc6199406a4a5d94e22a7c52e4f158cc64ca4258836294e30d5c5384e979e9635440a6902290d30da466f951310d249b40e596252a390d0613683409b4f084414a4ca182224fb2605c093181502ee32880bb19bd2db637f92c504e622ca57cc59917312a6e32893ab0d1a15a46fb8b6c868311540b183410aad1e4622a8ca087631e442ab40bb876202ea401c80313d529ae0b194ba9007200c3dd8b129257438436747139b4e1c4a401c80325fa2c4a401ca9b14d63a5c575892b16263c540eb8af913d6200c97b8dfa94d72bac589853b14d53d460e88f47aa2e0dca78ac53b03e538367c582ae9c130e346894c79827618ea23ccf1518f211ec23c8e0898f3461423f8e0c803f007ca02847908fe31e278ace0f233611f48c34f118ede236a2d5c6d10b561b3a585c1272b8529ae5358a9b16162be4786c35703be4acc9584f0584824db277fc2611dc20972406c261101a) (ReplayFast.packedGroup 6 0x151c2a185c906612c661ee83e3074a39fc01685db0c720b5458c489385ae2b8c71f88931a2e107271fc2e722be20fc3194d17843e227419794270a8d224e68b889d065e0e642e48ae31cda224c58f4d1795c639b42a1875d27412c66147812d2b852b8e9dc93ff16f12996a058398913b0cbc16b82f505de22746f592fb063e49fc1928aa90d3e57347d1801b14ca516c9ff854729e64e845894a6585ce540c31d489d86060cbc117889d0a8e53cc7b9889d0432091c11782ef06020c0c19782d715c629940f38a7129c20d8a532d4f30a8e29949428b130f8e10041d1916095c722742a3832f1f4a229a532c4fb14ca29ec1b1489d865e1adca2c85c5113929a65718a6915b6561256ecadd0be217cc8cc4adda17217bc861489da7fe08b419786b10d360c84096802d080a042c11782d728b215c41ee8697260e0864123932d043e0bd418083031f4a54fca1d836706ca0d442b38add0eca2274259847915bd22763b2905d15f62b6c23c889d1609050e0a18d0d0bde345a56ec32f28b21ac434d8321045a04b416b953f04320c0418182f5043e4ffc98386970ae200b4a1d83650ace101411783dd0d6e091c7d290ab095e3a2482e8b0515f52b6e5718add0b122b6a582ce7d27ea38fa57dcb1915f616245824e899d1244d49d2543bab9a2b1c38c8634a86729c4121836308ce0352a13d3ff103931e627b84af14f6031c63c541da2be18eaa0dd23f1715505e346910b0c651806300915ea8232bcc31a4ca1a5f232829fcc9ef235929d616a828e8c6f18d431b808902750cc6198839885af29d416b93f92ae20cbca03d30906494fe616b8a75065e1ffa900d20123f210c46af53f7866258d29cbd16116254c2e02b92daa36f1b1c35544df80ae0f8a16bca7505ae095cb478e2e85af0cbc8db82272616595453a948b060608bc80f826305ae137c349932726bf1f1c58953278c0a457a26fc1c301fa07c426f8dc306f94c2e53a85470662234c99d52d78b8e4b5a8dbd57114e91806a8186011bd9442e24295dc828717c40a150bfa216465c7a191b7261646ca5f0c48529112bbe8be8f41064e42fa53aca75065e2bbc993854717c14c9e53a93f697c32f848d75303a40236149d084251cda48ba980c3df09e64bd61d187c6a50300b400d812ca4e73e8c192506d86162b34a7580571f8119d605f80cf03e10ffe34d8fdb0db64ca41ff86749b0f175c306946507692c46200841c9603029c05f898095ef0b6c97a49ef95ee27bc5808b109a4b00dc01a8c088c4734946c386231ae92f069af9302903b098c70383908ecb1d9440e4bb187323d7c1c84ba79eb2501a591d11f00ee04a41924b17a6022e9a586c5370a6a2e8257ec53717c929b61eb84f2925b41b491d916b0d0248ba444c7c70f7715d427942938662527c19887bb0526222435992610d4e19bc8d8935f125922263dd93ff272e2222496cb0d164624b457e81d9162e2ec2444c66f06622f04444935f189922265868b2315fa1cfc53647bb8a765952149c3310d6e1eec4448292974f35148d48419232d22263dd93ff0cde2f041988fa527fe2e9ca9f9285080e1ac434d831f06425a3c28c888897830cc4a0b4ba7a7fe0cc47d28ac7080e1ac434d831f064208b428c8889250249ca5cacec90616570c79f93f8935b2e545e04293ac6e2e9c40893ff06625044a9f8391250a03ec177840703e24c9c14981c11359504640893ff06625044a0bc5172b8550469678fa5158e101c4d653c18d3e0ed279fc69f0bae176478ed063064126b609e8f1d1e720fbc4d64a8787da457ca5749ad950e26b253aca750a5e5954a794a75865e29d42a38fa523123cfa9c0c13d1751462609e8b5a96b34be471e86d0963f2c7c8c44a758f7629d45ac488991124e0431f8641027a2eba53ac3311f4a4ffcb1b8a74a7033d0c79b84111e7129d6738866f270251047a2499594ea09b44ca4b598f762d629cbd63710052d665ac8b8d06623e9409e93ff270319bc5bf8f44a6fb24ec5b781d918654c365f481d912d54c0e58b8b22a36b09b44cb4bd1898a2d2a36ec63f0db92f065cf8be70b122f025cacb9517a22f02563c0d326191fc60e8938118c5008e56380230fe1406e07e84f883f30c7c190805503f1306e167867280470cbc0114bb5a6fa543a5d8c58520363e0c8da402380462ecc7d2813d1835008e011833111a64c0c5d892611f4a19bc79f91b1272e190c09e8bb4a72f04f45d653038a7a4fda6a0d199218617cc8db4bf797f24f0258fcd410826464a3f8cac70fe2520429796548fe32b1c58f832f17c21fc48d74be1963a2ff45f6861526064ee45fb47f18fe22f82615c057011a00b40964be197c22c745fe896503b24e5c6154bb186623e94ab78bb0963f0cc458f86b6a8174a14a344b1f86621ac434d8b1f280b145c19053bba6024eea9cbd28528d2132c6254939a72e146449c53f98a1e1a8a58fcb1f2ad908ce9cb823325f74bec1924b1f86624fe435b4b15962a2c7a9fcc53b27ef58dc5ba4f279e8a3cf43408f26958f2b4cb1b8ac6a7df200c4fa4737a58a195c39b53db85b21b3a19dc08701060cec15753d791ce17929eac35110b220e28fbc02f05f208748fb498383b2260a9e6c1d712414f1e1e5887ca78b1bb49e54f119e224c4a9e1c4cb10c94f0633791b0a5674acc51f53bd845e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc192869b0d3e0c3410c90791a8e49fc17782f519030a3ca084af3a6c20e9423384f90891290e197927f063e0c3417782f5051e0c9434d869f04321ffc83c802300e601d43508fa307a62bcc662836d1b220fe46a18569076a290c68b4af3865e086401187ff00e60c7c1928fa307a60bd434d869f061a41e46a3927f05de0a3c3589353190215d42b4859728222bcc6b18bf517da56dc8844d63a6c24e2a6afc59717f22fd4adb92389903008c197831f0d361ac410c87ff00e63e941928fa307a60bd434f830d20f2351c93f82ef051e01d49a986a108b20ed422994110cde2fe45fa8c8117522f5ca788bea9a8f0fec38d47ff865e1ffc1978d4704c9357625792049a8f008c197831f0d361ac410c8d5d1c124d4c6a38b789abb0c04177832f063e1a6c10c802318f235746c8932907fa533a6aec32f1f4a351c2a288a69a8f0cbc1778c79063e0c34187869f0d420864011913307a60fec22594cf076a4de425784612409350e34f869b0cce1b34259863a9a2f12cc3664d078afe2cda640d44f1765116e88f807700920c92036c45b00d92f660d095c2961b2c342134a7d98221f1a3bac7751e69268e53e8bd513464b345ec4c7d88c20ba263cc31f04c20c341224bc19f9e36725d3cac7250a54fa586d2f507c52bfe0cd834c95c732746c08c8119aa31846bc8097820a025a532c54f1af1231e8258419207521e673c81532cb910a63e39147084f10a44638433084e10b46ae4613a7423d649cd8ba6858b0b1465d442f90ee21e47574429918e10bc21484211b0110be6b1842f23f90b5eb4794068047008c197861305ae0c92011c32f0c26008c09293091b8e01da309c0230ae6008c309883d8aee150a309d655004615e453280230aee4a5ca7986130dda0cbc2b99399260213cc41e4a6b9b6637046eb483d95fe229441e4a65804615e40118573004615dca79861309e62bc4463d201118e108c2128d84918f35f4215922e914b2c8457084c9161d21ee2bb857907b9184e01185730af255c418181e92b29008e19780228c03229465d42118c02084492b931b1071180618594eb264220e2280c9b5133e266c94f89b0878f193c30942c59eee10947ad4023858a008c591830101ea0e62011c2c5004615d4ab883030ade1402011c023058a231c5358601273221ec701831f24fe0c943c0826504320c346ce887d1626573428c82ef06020f1c53287c690f708641628601043e2b8c43d939914d6008c44985db103a4bb457d851b2b852bee895863895c74e6404483a5112521ee123821f0c024e6446382c50432224c01683a310f62b8c18587130d562382571c22f118e0b14011860105de0c0410c821f2732224c1d183c7005a2c4c8ac8b1714cb593463c487b8db6146c190460194d6231c01182c526ae180418f832504ca098410c86a1061a2c4c09482ef0602224c1228adf05ce119c23084f70ec9180610f8601103a1804131821f045a008c9ab8a6b118e0b1497682190196224c56f82e708ce1184532887a95bf17541da85ff0c0e4c9c18596630c75180610f822d00464d5c46382c50602180404482e71126119c23084f710f71d945894601843e08b453588c700460b1410c80cb1126176c1da860110f6573418587132b1118062ed83b506c618e4300830b2b9929ae1139136918f2044162487b85ce5072408c6b115c61ada3fcc2e722be1ef2011c2c50ade008a3eacd99126e29cc4c98b3904da058c76c45e985220a5405f80cf01a6231a149d0bf2181008e1628023064a146c011831f058a0a4c2ba881124fe1fe434f8a6b0faa01a42f48b132742428c62284ab25ae21ea535d3f70a910a4e1628023063e0c341928129102249fc3fc8893052614641d18d8b078e1f5463e8b128c47267c4bf89a7133629ac480429380460a4c3ea82c500d20c7c2ba84f30d3e17a49cb4023858a008c2ba95710606140694292d087ff1aacb184023858a0ffc149802300d208bc3dd8d0915f636145e095771d790ffe16282930d6a08bc116821f0f760ffc10c889307464d7a1ffc2c510220a4c35a80690f760ffc10f822d099e0c6c131821901963cfc4498adf0bfe0ed21ffc21f045a08bc35a830105de091c14882190196224c8d783ff0642140428d8bed1b0e0b9c3008623162610ac9004069961a01a2408c811058931f627987c685271524011c2c506fe0a4c0114c718cea0e5a5e0c80300d219bc91d8b1597822c5257dc56915f62c349814afb900601a44f78597246d2b8e34d940495bf15a42ba8471113b4a141cc489390fa3c72267cf330a390b1619782c5099e0c7c192869b0d3e012496d471b849e1b6a267c2c5065e0b5e12a968f07310b1644e82c52ae2522c0e192d70d290b1644e832f04ca2b8c44e832f1f4a0b5c117822d043e089c71f8b191126200c38d8d1715f602b41c88e0715be11e4b4882c518fa34fc69d8d39099e31c263ecd5f18fa11fc6be4afb9a2e08bc11382d7065e08b410f8b191126200c2b8856b0eba165c9fc4a6589e6410427b471b913a39f4197822d044e299405684f320820e6427b871b095e22741978391045e0b5c116821f044e2c64449880315c638fc7d28e070ace0b146838d3b1a8e350c2fa8afa858b3a2478581511e7236ac1628f449e1738448c982c523613a2685e81511e1529962b88a649cfb) (ReplayFast.packedGroup 6 0x172633384db88ce0cc2149c69f08d221f2134c07504aa22746c8421197ea19045f641e9860631ca0d9ca710c19023e197808f03660c8434d86b11d4e045e2b78b78811f06cc047856f045e0cbc011926316f1023e0d98023251e1a6c34f856f0ae64b6c039811705ea023a08bc32f04c9023e011928f0d3e06cc197927f0ade1a6c2b992db00e64c2c7d28117011e0e34453408f85de023c1c981e709b5045e19781b324fe008c947869f061a15bc34d857325b601cc17795cd009e4c2c0f4811718f20cbc7d281b324fe4a3c2b98023011e4d4c34d86b104c2084421d86050ace5a0451c857117da1f5423c964a8423170c22541e9865e06cc93f808f00464a3c34f856f0d3615cc96d807305de4c2c82083930b92079c06a81e907fa31e20f4c44b004506ce011832f0012087c113822d04220c84ae182690d361ac40d994b7060638bca608f6103c607a41aa872d158e15dc97780a90df24cec34984bf088e1fec835899b134e14a44da41b380460cbc10883210d361ac41878009044e09a4116887d2b86087c7d281b30e5a2b1c3f8882d0e3224642bb85450ff61f8c2b681850c6e0dfc1cc857903464ab42388293125a26b248cc1b3065e0844ae180091f4a3d7c5d88255279520b6563869f0d360feca6795350db61994234824b06fa2bec05e83a52a5906ce19782111f4a0c8434d86b1001206cc2bb8545105906ce19782111f4a00240d9882d87221f8e12a8c7a83670cbc10895c30012087c1138631051e008c190869b0d6209a4116887d0d3e08bc29785450aea0f4c2b483912a5e0c0412a81d5250a13e422583ab07f618e42958bf9036518c61778c7088d3118431c4211865e084471781a1065e0844a608e2f03860c0c004822704d20c6c116821f004611a434c869d101e4b6a19ec26d0c960cf2234c1f10cea482c03a8562852745a49138e3924721f8c8984211865e084414981a107310cc62ed863a85a74d9c562423d888a098a108c2930432002418d821f045e08b41978211025a043c085823d05a61aac1988d4d17624a941a886310aca3e0cb3543318b2e084411e800906360a4c116812d02160b4c3fd8545065e20b2169c009043e0cbc1988391176220749428ba306a108f6004822d042204b4085829304320c6c1178227065e008c469854512322ec49f68469252a042c1a882d30baa15acac388c304792466108832f11a61fec2a28597105b16bc8d6423d8d7a01d411e882d07fa112235ec2630c0e113211ec07514e233da108c2930432002418d821f044e0cbc0658123226608f428b8f490ad21aac5d886a30bb6084211ec1230432002410f832f2266145c11e44d58afe417211ec02307f60f0c065822d0aea1134224807504964adc11e44b192d64c346058b4e85270864004831b043e008c12a82ef0602091c149811f09aa12c435e814101aa0fe457b8f49089a113c470891928fd2bde004857704aa08bc19785450d6215b493d81a115b91af60b68468896300241498255065e3e9425881a1114d12c6149856d065e0a4c7d284b1065e00242bb85450d6249ec117825503c62b72258d37f1f750a4e004830104aa08641178227065e1af44398a1f021e042c1498af727da0e341b284b1096e159456e4af785261af41978af711a62e9c1f54af78012086435e832f045e087c116889316f111a61b393ec8527002410c86bd065e08bc10f822d112609540118293089a113c24583e48527002410c86bd10e6087c197822d11260954117802305263e0c2cb952f104a15ac8f642938012087c197822d04321af444988730216043c113822f143e0c0412a8293203e4fb41c6836515ba11a42b24adda0ba290e5de94771791268e5ce8bcb0afe2eba3ffcb9d17bd0a4e1978009043e08b410c86bd11261514358869711a621cc085810f044e08bc50f824722b22e9c92e86351526159414987ff071a2ddc4d18e711849268e4d1947716f51ffe123825520ba2b745ce8b828d7b002412a8219063608b4011802d025a032c1e186bd1e92117e22f844c8d7b00241168611805a145c096445f87f60ebcac4423d805a2f343068d87276e12bc23084f880130cbc011927f064a0c7c10c869b0d3e0c343ff9079001255c4181948b0386097470392ef0cae43f2004c32f064a0c7c34d82190ffe008c03a8009047a36441cc81a1113908f6004832f064a08f422f81a5163516beadb8d1b17a614062bf8bba88bf0cbc22f4397a42a439c308909e847b16bc2b6832f24fe002412e870d004616bc2bb831f0d361ac43fd85450ffe01cc10c9353061a0c3c11e82451abe0b6431b423d865e49fc12e870d064a0c7c34d869f061a086483c802300ea1ac4350824307f6533c35e95f315ee51941cb83b5047a0f046f28501131d1af6a1981e3073116be197800908bf49fc5d841b3ab6e1af43f587ab0b5e2f5a004c32f064a0c7c34d869f061a08643ff9079004601d43589353061e1a8493f824f05de0bd41478d47148615dc5fb8cc51b224d1c6a185450ff646bc2b683f9092a102cadf845f076a0f04221925f168200245c38455178d002686e91291f8e38c49038f6b243e0afc0d980df0011117e1d2845f1ac52fde0118a430aee0cbc18f87ff064a1a6c34f830d043241e46a386b11a2e15143fd8bf69abf1fec2a2866f1abd345e011832f063e)) (q (ReplayFast.packedGroup 6 0x1a4c8bf89a1085a105c2fd91ca84331c5c35b8181063e1f54350869b08b603dc6d3856904311f56091811d00120dd40f9831f0d361ac42ba8623114e4d2c2b4952714fe2f0c560818f12a11c5e28b87168f1703e422d471786421a6c3588548870329cc59c818f154506860c0800903420c2cae18dff0246033c23041d587022e520d0c0090342087c117822d112600b40ea845b049603e405e81410f1615d43ea86b70e2d1f561ba86b500d2455a3c5c1d508b606840c095f501f2092c1178517064215d47ed878b0e2f2c4c68491a9247e2fc2389ca4322f907560d0821f045a224c0ea800903e6298c45341d58342087c116800903e6075428b93ca87031a9c2a441d594c6224a0d0c00906ea06040f98325063e04a4350869b061a369c31881a108b603dc05f81d5267e002435a80691bca0e044c246318a2e0c92311c1f31162563c2584611817e09121ffca5d0f350dde06992e685270dd445c879a830300240f98181044e200419782930a860682149c181026a089c34d832f00120c3c0f982930dda1acc430432f88b64cfc07b82b28527060428b880083030cbc2a186b7065e00240c0822d07fe0a4c0fc81f306ee2182149c30b10fa340414943ff865e51641ff45c994ba45ea1ffc181045a02b4117821f065e2c6400481f30a961fec30883c10b9221f4018832102160ffc70890151f6206246e443ff8ff6152c1ff83e7017a0344622911f16210ffe1ba8623080a0ffc4288b1e8c4736ec906864f21e117260f9802d025a17221ffc3ff161918461978af1030208bc197822d09e60f042a58b0d06ef002422d824b2af60dda2f4c7fb0a96172683b8539a7960ffe12591568783287c376432f830208b4117821f0012203c44985db065e20441e0845b04aa03e4abd86930c9e0ffc2ed83cd16260eac26dc8b922fe45d420b9178878320440c0821f045a224c016800903e60f021e6d59b0c650cbe0c0821f045a224c2ed802d101e0024197830b0d460f3422d84d7817a11862b482ee879b15a401681f305de033c17d83c70d4e158a1e3c02d07831bb4430432f845e00242b4832f049600b437683750b2e290c577437780d215248ab432f805a1bb40f9856901950bee06780bd06110bbe0be83e684b704449a3834c830300240f98325063e1a6c0c08fa300921ac42a581a18e4e229a0c0c31f064a06046c58aa883030c7c192810d24fe0c348318569030204a434f869b0d4200240d0919d08ce118492d83c70e4e165c9b48cab03aa02fc32a8b230c6a1c3412d41d5848a3bfa0d0c31f064a043493f830d0ad20604094869b0d42068405f80bd01820a3c0a08293025202b493f828f001215a40f981d5114e2394359821980d2379431141d5a4fe0a3c09480ad09e600241ba81f320c615a42ce85190432091433b840703aa23941778ebb03e622dc458808b05f649943218e1685f70c9c5a442ef935a2bba10cc0ad09e6002493f81f31dfe2b7c17381d5049e13cc1ba81f3043222e48bf891d1ff61a0c810421986ea26b48be8e13122d075682e93bb13dd068659183250ad200240f987270197165c56e408f927629dc4cb8b2b16d2462404981631b410026047802304320024746856f06ee2de2004c1d50432023c0118e8d065e002410f822d01961aa47d281a111264cc42a283cd26762074177830107824a1445341a1811e3a34065832f05f615dc2a28fa50d360c8400481a10732095445342fb805a0cbc04780cb0d360c843548009045a086401183cd025a4cec1e186110aea114417d844c8783236c06a8c1b0726071436940cb811e0cbc00481d5043e08b4117821900463a34662836b06da032c0188893266221f42a283cd06424b6c08792a50782135c22783fd0bfe236c18082628783230c6db844d241e0bee25592ac8197023c1978219198a0db41b58009044e075410f85e90a72008c746802d019615dc17d85451b220fe488884490782238492f831b20b20e34197808f05f6002411380231d1a15dc2a2844924be1fec0ea821f0bd208bc83589aa81970cbc004822d005a032c0968fa50046023c746854504320f3463d40cb865e008c0478219001207541e68cc506da0dac06583c309b60c842ba85690d3e18c42e4889d0b321b3499d86728b930c046c883f90b9118c61fd85c988962b9c1da44db80460f0c18d8ded0663145c22642698cce119c31941d58432023c1978009043e089c0ea933505f609a434d8331064109a669e8cc51b221cb42e441d5801208b4117821f0432023c0118e8d065e1c4c134869b0d2e1aa419081d50a8a04b401683cd103a49d48ac83e5090e18e21e6c07504aa227446d839083ab0024113808f065e08b40ea8269811e1c4c004822d045e089c10f832f004608640f48e8d198a09a439683cd0a8a136c96d83211a860a4c9568db71f39136e662836d06d6176c2ea92750ac60f9418084d71b22113c33384b70d990f36113821f065e023c10c8cc50e5a0dac11688930196176c23486a31a8615a446d83cd0602158a198cdad05f63eec363872d09b6236a0eac69b06421c4c08e822f043e008c10c81e91d1a224c09185690aea1aa434b81d50a5e1f543188391051e0c04579863883ab1f8c38b86c70e5a0754198839908ce0c0446d47e38726075438bcbd7150625645d48717178d1f56363872d0c6d) (q (ReplayFast.packedGroup 6 0x379243ec2cf061111ee1ba88b123aa476c70d847b131d214e4298448885300240ea844f0b3e2d7c95b842926f2099489585fd0c712186004807106b615dc3fd84f30b92103c3e383dd08b608bc3c095f490a712bc42e459f9c9219dc973856286b70d6c0384293aac204d20eac1d500e2022499a802f152e231440082271606069415841d580e2022499a85770012075418f822f263a0a4c35b8b78852700bc41683a506ea150c2a286a70526167c425c84d0c39207640e884a8b3f19545c2824516be4dea149c4b506ea19dc33780cf08d6167c14941d580e202242bb800906ea1a6c0ea885329ee4d4c3fd88b922f5217627c80750899214e0388089266a07541d28577096a00243ae85c9081e13d407c8612905b18bc14a45c986ea17220eac69b00e215dc0ea481d86c20d7c5304817971a51045c447ff93461ffa409c81710250a8e151899c902f10c49f98d6c885318345af8262884310a4b2c8262881f1084a73840f23fa10548f948118ff6108621091068fe3193c32d8dfe8843205c8fc841723dd103e210840f24251f8e07f83088e2f35548ef8419239d0fe61d583f915d11c4eb4c82aa8c6334248ec46298a821fec2cb85af23c1187661f899516e90b2e13282cb04c1140e5fc8bfb27be2b3a0b5c63914ea18ca046d23f114901c6038816b24c602321fac22f2b390236314808c86f319bc1bc43e1a70645ea046c08d063e1a7c97d821996522de20b5c219045a089c046816b0e2e0c2c7f343d38aca2f84a488a9282ef07cc1e9416b8e2618c40388219045a08bc113821f001207cc046840b0e2e0ce4764830b2b86140c12d8ed7025a4a047e080d1035237dc081834d06a20fac1f0867b0d6e1f8c2a681770c5e1a34223895320ba2c1430e87b90f6e1c2c3b4816b1db60fd47d547e383e615ec9bb825520ba4d9c5bd43e187c21ada3eaca4323590f86068871900120f8417d95c325020fac0f98447123a2dcc8718ef916ed1c5e10c8009045e0dd40f988b907a51c4e2b08631843218a60468623845e2de2267c1d903ae2b0222fc7fb22ad0fde0c68916843302340388325063e086493943d3923a30b210cc073001207cc39388a70d3607563588544811b15bc0ea822d044e087c038800907a6086435b808d04aa117c190812307ee3b2440785690d1e0bbc06786291bfd117e18d84cf08861a52046c6230642117c764808c88bf418c40783c308bd18a609d864f2b110f4e00481f303aa08b41178227043e01c410c862900ea092c1e9832102460fdc7649063101e15d41e1856905de033c06886b71bfe13e409d84490d460fec35543f7801201c40ea822f03e60864314824b07a60c8409186ed06ea07cc2b485970d6e22642d78181204a4784299891a87a70c2c18d8375099e0fdc1e946298432075403880090c460c8409181f30dda229a311c30b063602341e984ce84330864a0244db8bb606ccac443ff876a12a423584f9017a0bba10cc1d500120c2c1ba822f04310a4e45c871283ab15bc038831f0d3e18c4730869b24fe0024a7b856903a9086645c85690b2e1c4a0eac59706ea226438941818b2e2e842d7813d1e9902361ba856903a901c600481810526116c05e80712af603e4046821924e608bc76285030d6e2c4c45c83fe811b0a4c22d8071043249cc113829308b602f400480710432140c939822f01f20304abd933f017e03dc0c0912b0a8e1584358869b0d2e0c84940808d0d86136a2cec40d238514e620b84112379136e203867709b615c452e91790ace168431a846d14d22c5470c91c48a070c2cae18fc107cd0ffe8bc917f084645ca1c0c13d176d0c5e5a58b3513262d3c55182e12d290a4e14986b703020a4c2b083170616570c12d927f045a08bc09a80090a7604b494084df0216101494a83e7069a0d446fb92c903860e042b8916d0ace170c31783fe87030c5c18580092b8649fc1168181052614ec096810b07ce04d4067856107010ffe82e847927762b6a149c3170616570c12d927f045a00241498219025a042c1f3834d0386229a1f0c0cf07030bec2b1431787020c8418b862918f50e0610c8381045e4bec2f5438184324a0418b84df0d6e2c4c10c9281062e0e041e3cfc90c250e065898427062f0c5c2e28180862f0e0419283210d421a6c34f831705250e0610c82932c6e30ac14981810ac21c9c004821906ea1ac434d831f045a04b4016840507fe170c9dd437997f24602149c547043315bc0c041a1870224da0c0c00903e6060405c8ec906f2116c0d083e103ab49a406380c303e616743cd905d256a214c933885c834349a49e541818012060409a869b061606840ea86b3043107562a181a1830204d4113869b065e0c34400800903e6418c0d086b3078d06860c08227065e24e409a830b00120c3c37681f3052506060c081a103aa0c2c28141d58342075400486b704331fec1ba917b2b1e35c20eac543034300240c081f30342086418595c31bfe096c05f8b23114e00241858dff24fe02fc59182f1043e075476b8262843300240f983750e2e1adc10c832506420c3c37680690a71086638b800903e6048c10c93252592188a10cc717001207cc10c8851024615d462286238282229a10cc129024600240d087170d6e0dd40c081f30432087c117831b101e2c4c2ba86ed0c46229c8bc845b04aa) (ReplayFast.packedGroup 6 0x1c40148b0b28b2075213fc71905b651e20eac02900e20c2c09a819700122c2c93f8ec9266a08bcae1825b0a961fec0ea86530fe209fcabd86f908b6229a13fc02924fe087c1858ed700e22c2c3fd854b2b86096c8ab41d58af20f7457884f310220eb42fd8f72805301c400481d500524cd40438015004a030c00692690c6e09fc153868d065e1adc223931112a50cbe0068089010e0dd44778899227d0a9e00481d5005201c499a85770af21ccc0438015004a18dc13f856d24d2031c05c84f9054e58dc2b083e507d611641dc42a7810e0dd4477881b10b623e447988991f8509fe0388029266a15dca2c889e8053075401482a704fe0cbc11382f9118a082c12e432f854e0cbc1e29258865f01c4004837503aa0a9c014827f005e0a541ad85770c3909fe00d802d005e18dc1978135044e0be413f90fd048a0972197d5cd0d1d0a9e038832f21f221ec1534379a3d6474420f8d56865f1ac4a2c869b0f1d0a9e2bb925928b22de2149ca89152109965c391b514ed06ee40b8b7f16f900a6132802f03aa00241ba807100520e1c1d781bb052618cc1ad82a7044e0cbc1bc42a7805e00a41d183af1652002403881d5070e18cc1ad8577054d0cbe197831e86b701c4004857710990cbe34d82cb087e53da149c1bb00520ebc1d18b2900e215dc004802f05260d6c1538227065d0a9e14a82a686b7002445c429380520ebc038838703aa18ca0ddc029075e0e8c59480710aee00241ba83fb09e6086458987fb0a8206ea10cc3fb084106ee44c941b23b500a60178071052608641ad83b3005204d4113869b05961114a7b4029805a00bc14980290432211c0dd829500e215dc004837510950ece016802f0052211c1d4c57716f10d6e016802f052600a410c8847075201c42bb81d528ae2de210cc07104320d6c18f8009026a06ec2bb822f109a0eca207c5f10bde43121dcc44b256e1f8c2b143b386ea00bc14a861c852700241ba8071037607541d983b9081e15dcb1b889917f20a4a207c07110f60eca1dcd4cf130e21ea1d9c21900e215dc1ad831f045e2de42a186b30d321a5c1da435b8d424f02153c3750c390a4e2a582a6843306ec0ea83b3074a0864a2b835b077201d42328293081d11961d28d630892119427c440f874a07541d9821928ae0d6c1dc9637005a1bb40388577088e15b422c43b9889612a490292b70ac50d6e10c963700e20e942bb800906b50cbe19782ca86b713cc1ad421980e20e942bb83b304310b5e1d285770766183487e8609063e151412582470d790a9e3fd91e4837707542ed86330bb6075416b9457081e0ee403a8af300e207542ed82d728ae103c1dc846b0b2e102c1d283f90aee006c016800906ea0614376844708b2089c31b827904ba0a9c45c81bb148647748f49083219619f400544598b2e00241ba8185008e21340dd8a43239a47748e091e91c3a17bc33e847f168906ee2cb91eb239e477c8e18e1f23ce3d3c03084a500f6037c61c87ff135a06ec37986470ec50ee61d2802f08960b2c11383b8881f01c41d2857709e60fe4004835b86ea22e4575835b0a7246e421191c886b7473c2ce91de85af0e941fc846700e20b5c1ad885d08910ee62ed802f256e320216bc57709e62c4c2a0840e83ab01c42bc807103aa0e1c004837505ae4cd40138087002a009493490d10ada1ccc22c83b90ac223bc460889110363c8c42d4459810e031425c8e93241a23c216bc07103aa0e1c25c802f075e43442bb82d708f6167c35b86b10d361a9c19089a10cf2116496f459f875e0e8c10c447b879a089c17c825c85af075401790d100e20b5c25c847b07f64974131843f0d6d11ee25c8407084315dc2a186b485af01c40ea857700120dd416b866f11320fec2b6862885af07541d182d707f308bc55442d783aa0ebc16b83fb07f10b5e03881d50aee00bc86883ad0036002425c8b130a961fec77f842114c60b5c7b985e9063617ea1c3c08907564cd20eac1d504cb15e403841d580120dd403881d504ca58dc1c386b70d621a6434d86970d4e04d418f83210782087c116811f024e0f342a189a107720ed422288b90f364cbcae543b9a66a08240628678870f099400481d500e211ec1c383b9044e15842cf84450d6d0ee6b1a8264870f5584190811f279e0e1c18f822d043e0ed4351933504121a9c06283b90ce511ee1328071085315dca2c43e1817e030433b426587c204d4113830d04ca0be446295d92c4d0996038835b0aee0f8409a87fb10021a7c113942b10c20994214845f834a0aca214c71b1f7215b43ea4265889e357413243e1801201c41ad857703aa10a42e483e100e6011c3c5844308be087c117825507ca245c14a88990ff60dd423d91431c360a74889445f87c20024038835b06ea07542e4878b0886011c03985771126093c1ae845e8f170f84023800900e20d6c0ea85c90aee11245af878b04961fec92c800912324cd400691ae92330dd444e88992396478c86485f317d5245e2ed83cc913b175c9db478b8aee0c7c12e86a10d3e1c341da87fb266a379440d43e1801201c41ad83750b9211349cc889906ba0f822e4c5770ff643e42e483dd0c261e2c2074429801201c41ad857703aa21842148073008e01d4429844310fa224c12587fb001201c41ba835d22ad224e00480710aee1fec23d825d0e1a)))) (q (q (ReplayFast.packedGroup 6 0x5ac00588a300520c6418e828300c60fec0928181024e17546db844d074e0e9431986631516097c2b992048017002c014833302d6049c875400b830205ac0148319063a01c41998009032606cc12c82510016243c221860d0ae6214a005c125024e002c1f28439074a00bc30686650cc60a3c749400b881611241fd8127001617ec2b6926e8017002c2b987fa80170dd44968899001506ce08f8125024e36dc0d98241042a11341f283b9254508561fd90d10fee018a0d9c00904be0eac5af80ff07f61fdc10a8062832706040b58125024e00a418c831d00e23b24210806307f615b40d982511b6e113492883a71516064a0d9c07102d63b24014831d0632108403183fb024a17540c0812700120ccc306860f0d3206cc1d580750886136c44e816d160659ba0d9c3fb0baa183c34c860d0cc615b46db807504b2011c26d816d1bee59bc1a68ba30b961fec2d795d3195e48b20c0c57902d5002e8f291e32102002c864416b870e145c014807102d60e1c2ba82510302243c221860d0ade214a0c0c07100520c7418c816b04a20e1c199857505ee09640f082b300ea00240d988990ad20dd4393856f03010c5e5fa8bc70d822ea20c0c1f30302165c2d241b386ea078418b8439113217b48e591db1c36478c84091432192126403d80df001a07f49ba81a903650c5e2b4844924b60c5a17bc1231d92108422c856f075a0fec429860c82d700a418c831d0baa01c400482f702d60e1c09181290aea11f41b183c30a2610d435183bf11460a0c831447d8a2e0e1a1b1c44d07f60ff42b78362842b175412082150512530a18bc37511320c5c8df91d508fa386a1b1d20509f2097c05c824120c505ae0b5851b02d601c428b845082d7002417b8029063a1754038833325020d8c02b930b07ca15ac0b5848904ce12f42b88544897b113c303825f05ba2a9c3738a7682d70bdc940805707ca17546bd848702d50d8e014928106660c64038844b08a215142b8856724de496c2fd836285ef00a418c831d00e23b2417b8421070e11661e190628843175421042f788b20bda1ffd57b27290bde17b8ec900520c6418e85d500e20ccc00484bd08f2097c12084d5089a1514091850f20c615d41ff44d59d920fec8318b78897b3b242ea844b08a20fec2a2850f20c617fc72a447f8d564a8a23dc1d720550a0e2ea8241050511e607f93952ab20c22233d4871595119606981c729a1116e0458149013501c603884598ade0e1a210c2411ca90bde1858ec90baa089c71187cb050a0bdc42c8a70878f151c1e343bf87720eae1d5825e87731754120870d0c06220c31d43ab96be1832108c21117e106b609e8bba833724044c289b503ae0072038c029066600240cd8d0907564cfc12c825704a201c40d685770a9506b60c285770ff6428471d916b21d200fc9cf82a103fa0efa038c549084206b41dc933f00e20c8c70186a10d361a7c186851d009a220c159919c80e310841ba83b91a1221442ba889923c601c48ef442187720c2c5668e030092135c03b43b987720c2c566804900ee3f04576419b80520ccc1d4800900520ccc1d5825704a2066c1dc842106461b6c2a486a10a3a15d40268bc08843066c1dc81f306ea01244288077017a425c2a492290ad22264a938180877307cc1ba87fb0a96213448e902283370c2c566804900ee02f41f3819b021602f40be85691f810eae1c3857707550ed643c860119390eae01483330a92002401481f306660e1c2ba83ab22363f3cb248b1300d222241d186ed20c632621d9cbd7178e2b2c9b28bf4875b3b2483192f0875713cc2138b12870f00a41998b7886b7457c736868c865f17cc36c42d7a23e095488142a7854e352420f91b8854f10ac2088d4a8547395c88a427f809a494ca62807684b7111416541ad8cde0dd40d64219a502137a0eac3db278d06b644c863080e3229491f8afc805301c42b9802882f70b2c77f861108b503ae06996692965032e30695f510f900a603880291d920c2c585927f2b864cd409a821f032e096c2ed817b1cfe15b406586330756119c52a80eb1dae1a3c5ec8255160a1ffc82e40eb8756515ca53860d0a8a0b5c93e824b114d032e038802924fe08bc58580cb0ada165c3ea86b70ff5032e0148071061604d40cb8ec9266a05ec2ed95c304b649fc117821f161600242a285430816075476b80cb2af64e54131856d087e03ac0e1964281d739fc0e38c632af613e49ca80eb148646cc5c68c7f22e21a0c91a41938bb618ca075d36716ee31fc0758f7f035a4152075d36722e248f490e90ef246a03ac85740cb805249fc185807102f62c2c2a195c304b608bc775834d0326086421f80ca84333bac2cb830b1616150c09a81971d924cd493f822f019601d4223936308ce12f20eac21928ad071e069947882f701c40148ec9266a0c2c09a81970bb6570c12d927f045a08bc10f8217161600240ea817b04fe1fc432a85790d6e1ac476b856d054e2bfc5ec84090d3249ec0cd835506a2099c0e3835b070e379c11e832f05ba417432282a2870f0ed421f843b20ba11e459b8b3f0afe2cea1adc35b1bce4d9c82e435b876a10fc5a8905c84ff01c4014830b2b8600241ad827f15fd0d6e2b0817a865f165c5578ab909aa2b0a0bdc02900e20024585863d16de2a9c0bd8b8e854f01d4182856283ab) (q (ReplayFast.packedGroup 6 0xccc00481930662196c32c93b50e6205c42b782ee866305740058e5929420024014833305df24745eb8bf515962ea40f2c585003905c6566830b1d9237aca7582d31f8232ac0f2415d80160c2c764815d02e2089c17c82b3159a4cfc027825f0c062a2c2fe8f0525b505c6004830b0016057432d93b500421cc41488deb0ade002418580210016057432d93b5052200a43988deb27f603ac19980690a92090c2b4828282bb002c38381710ade002c004830b0042064c30680291dfa0572169c0cf052221620b8c00b005205c477e8029066600241858acd1c0604a42b4819b8a9201a40f980eb05de165c2d780bd209e3de403b814d1b0505c6004802903e60ccc18580210326183407587fb0a96057418e8257193105761858acd1bd64a0423284008043002c76480290666002441d8dbb241a193c665828d004252845ee8efd159a05740f981710252116483180a5196e0fec235860d0b5e0944226852f03360a0c258417180520ccc41d8b7882bb00a4005920d0c9e008477e8acd29420c2c1998c3d05a615141fd83a50c1a0944226415b83be019a010c0290016193c90694a329c1002e01483330012002c11783a700422ff456a8c0102b62a3c0ae8bf927be1f943f687490ec2319492389b282bb2a3cb0289b318ca1d2c3a28f57176d056e1d5800b045e2b341858029066600241d3802115aa30045fe866f17f24f7c3f287c302b65544198415ba7be1fb43b087e50f860d7c5fe89b30c4e5424133838303ae0d4414d829d12d206646f440cb845e36e4635942d2856088c1ea869d0d2e3594580871281934efca1a4021801200a419983a7004222641ba83ab0cde2fe46284021874e00a4199800b045e0574064857702b636e4635802117f22e3c1858b8106be1afc3f287ed0f861d84a9089b1132654e4969826708aa0d440b8899e8043002c1178cf51d922b3408f88e7165231ac18583a7001200840c980ca82b703242bb802906662e3c014833301920eac005822f1d922b3418585eb02b60a0423f8062848354e45c3415b801200a4199800b045e0e9c0ae80c9075617ac5fc866f02b60d7c1178cf51d922b3408f857706160ccc42f88e32bfe0ecc76b8e4311060e8c30a8dcf163a2b8422a8b0682b7140c4d7835f16850326005822f048203249b9802906662e3a064c15d00520ccc1d3824112d6075c5ff800b045e2b3408e83ab164a2fe45fd8615019226d419882670c4e1f143e487c30e121ecc3b087d10bf217dc1c28c69064e10540ad4241801608bc1d69373075a0904005815d045e2b3418583a700520ccc1dc83d506c50906005822f159a0c2c1d380092c0a56ec0c98240875b0574005822f159a0c2c00483a700520ccc1d58bf906c6015c1dc83cb07ae380c1d68281077e0d7c35f83b30fda18543b083c2877f140c9d183be85030a0419843c3894e24ba1dfc4a712bd0ee67e0834d06a20d541338b81286a1f943f687c30ec254e42538964876750d43e787e90dc6557c4c584c713250d8e92c800a82bb0024014833302ba15dc553415d80120e9c014833315a60eac56b800b045e2b34185815d153a0d8c4338deb1dae09021b1c641045e2b341858ec90662226c133810b245650e41a6415d80120e9c014833315a60eac5678ad70c82002c1178acd023a0c2c30a836306aa0d2c133922b0f8a1f0c38487b30fa24fac735886508321054193815c8757396400540cb888a10dc065825e874f20ec00543638f9e131c5518575154d0cc6113830b00124ed417582aa8017002c18bc577070d0b4e1858ec90052002418e8125023e018c09d82d285ef0c2c0048227050a388c17593b480170024014800b06660e1c2b78bf5123a2fac5f88f1f15950b4e72a828d047f08fc9da41ad86163b24091812905de04ec42c828d00e103ae08883e7039a0d32038c80f2b11002e169857300520ccc0048071001606b416980eb044e15dc44c83750a8a1fec2bc82f7001200a419983231d560c3c3768f4b070205240a38d51204601d412c932f2c8613e4af9892c85ef1fec2a2889906ea1c9c8c48f4a85a70e1c2b7800900520ccc0d6889906ea05da10ac2591f5906b60758227001200a4199830b1942085461e856d0ae615143fd85970b5e3de40d6828397ae119c56581df05a50856075822706160a0c0148acd1d9200240058071070e380c8318459042a0fec306825106610a0e2ec8fc4848707cc93281ad1ded084639893b481d700240148333001603aa0f2c07304bd03ae108846717e226ac5fa954315950086004830b159a065c0f28193048601d4010860d01d64de479485ca80433b245668b2d06160fec1fe890f00c6172c6fb8020848700241858acd03ca097c23c83ff05f6113c2e58eeb07fa1682120cd7b29d63f04039825f2a3e0ffc1a54215abe611820d9c1b302b2053c65641b399c20544776419384861cbc9da400b801200a41998387001615a444c8316801701c400583870aea1754004802906663b241858acd043e08b412b82491942203c2b786a30326199433185fb276a2c0c2b482150a2a227443981b32bd5085622784f9017a0f9c0d9c1610765064e2ea8acd1d9218341fd88731f1a496c319401f885e007c0a48d98830307cc0b5c5450ff63262005c029066605ac09390eb02d6002c014831d0302096422f418180e2) (ReplayFast.packedGroup 6 0x3b249ea8279037e1c9c199808f03aa02ac09181290516043c0178473070e2d044ac89ab27020a020dfd3d51bb606fc1a688271746097a145cec9001615bc3289619153604ec145868d060a0dc4907941682bb05744d341a1834207cc1d681991815066e04781d501560024199800b07620c2c5668ca1043e095c129819b05a605841d98f8d0ace07cc0b543b3a52a05f408c802d254a230c351818107660efc64c927529e50efe9c7854687674a546178ddb00261cc4278834b236e1a4a0b0c30b159a4a5410f82d304ae32842b48161066600240be802d08e60e1c2b781f303320ecc1df83ab012625044a88c55128d0efe59e8b3518aa2ce21d9c99b133e31544d343b18666023c0ea80ab0012002c1d983b10ace1fec2a281f307732a9c1a083ad0332375c0498996876306b449d8aa703ae2fb45b48997165629dc22a816301260ec21d9c333011e00242b780cc875b250448a8f0d12a10eae6048c670292368a1a0cb3d14e63c3459a433d930a248c5518a67156e0d04569408f801607540558333045e1e042f285eb0d2e17442e98cd316b20cf402b851b2c1241b40968fc12a9a4b1c012846f01aa141c047433d845e179434f832283ab0ccc0ea8b7903aa0cf418e80ab0f020ccc393831900120eac2b387fb0a8a07cc151819918650eae6bd810f20ce023a19ec33303aa2de419981d500122a9c19e87fb033215140f98c32867b08bc3c081d50156002c199833d1c7a4be497b86d3019e37ba19ec00b045e2b342f286970ace05fc04741d580120ccc0ea8727067a0e9e2b78330867b075428d9258854707cc15141d58ade07542b4800906660cf46508330867b2b2c48e833c815752ac6d29325015602b412f80bf003209120eac00b045e1e042f58acd2a761a6c0ea80c50ede24aa075cad315462ab40758ac10f222ada1cbd2812c12101420e4387930a248c5698aa3155a2adc049813d08aa36ba146d34b05190d8e92792cf0d9d0cfe4ac81d7067b2f1c4ac8729150505ae376816a85470a8c4c2433183e62ea418bc91d1bf50bde1e583f885df0a3c39680cf01a619a487286d4831f201442d8871031e2302151c923154603ac6054293930a25fc480818f133d0a3699186d082ff05fc0e4828383961b42140c09303ae368a027d69b009e33ea132d1270d99090e03c8e7a847f1b14b178632846f112c6cb844c845b19449458cdf0d9a1a3441296188433002c32882192c2e4c7c34b85590d990866669912a84275734b0c417183be05c2108c6a90cc2175430586610d52019463686ce835b194405dc0bb0d2e585c31986512c321a34ae6802f151902ee32880bb0d99066e12996188327176c35486611bda18220b8c1d711f90086124967a8017064c0b8822f00161e0472c802101964c4a0c9c00900520ccc0108171045e1e0444c85e50d3e538c72c85eb06ea0a540d681930ae222b4108819b136a25acad18b4f012637c20cdc2130432066c4b2833d12bd08660cd8900842724541498848842322644c28acf15a62b5c19e8a66835b08bc4428237177e020c151881a832700a4199800902e2538c010822f0f020a5444c837503e6064c616819983be075c4a8419383e626145698a6701d63fba0b8c009005200840b88333113105c60b8857303260664014419b83ae0e1419f87590eb6058c3a48745281e09949588569172d0666199895903ae0e143ad874525622ea20c9c00900520ccc565417180520ccc0048021019b2f5c0668aca82bb25fc786899a819b2a0c7868ba880e3133c07581df12a10086005802100e23c44004807105ee008400588c504f2089c17c82b3159a0a04014830b1d920ccc0ae85730ada0334031819907360f9c1a680d11bee56d40b8840b04be1a4c57a843d0ff616bc1cb923882bb01c40058021117a15d40ae417180e2002c010931282bb01c41138acd00160be4159804f05020bdc010802906664a0409685df26d901c61858ec900e24d6418b8071804200240ae8171107601c20b8c30b1502034c0688465042200ac2308dea80e30574185800b001219549da862d070e002418593b5051a00847648029066605c4566822d00e105760ae8193045e17ac3c093731bd641b20c9c02100520ccc0048193070e15bc5f6891d17d62fd4565864b2a11064e014800b1dfa2b341c381718042002401483330ad206b20aec02106163b2400580290012064c0ae822f0f02538c0b8415d8052002c0c9815d03363bf4005802106163b2400481710ade37aa0cdc02900163bf4014833300120574005819300420c2c76481711bd6086412f82f1276a084c015801903361aac908421984f208fa0b8ced708ca0b4c922415d8052002c0c98021066605c42b8856f0d1e1a341ee916d04a62b3494093e702b9064e12b941510a22b320b8c00b00523bf4014833300420c2c7648acd02e2380c094863702760a3431990630d564c720b8cacd00520ccc01082192502152c202815d8c262bc2087d4eb05a620e2075c4cf12450086014830b066639640758021019a2de2010c0eb004255f2075c00b1cb20024010802906660c2c764815d02e2089c17c90ff159a0acc02781930cb203ac7828a8b04be15d40f040eb81d64a042a287fb1f8204b412183e7021e37dc54985650505064e5ee869309c616ca0b8c15d00163964010830b0052))) (q (ReplayFast.packedGroup 6 0x429a1a0c1df13a90cfe0eb893e867b2a143464333a4aa4cf2198c5b50b5a58fc9324079981201e41508e8a864b139c1ee876486474f0c3d8943e86430f8443e408d811a2f945e88b20863f0a4c018431b80aa08e218cd44d01390c3e06780d10cf10c363288e5b19be1b340e884d88617473c2fa90cc85ef0a149da409f850a1dfc863809f06c90bce14296110cca4ed2177c58512790b1e88d96388553162413542a38126115471a4293804e47da134c5db04d10a2e2ed846884ff450495e4265801259ca0dec2c7037909061bf929c835b1b94b0c865105fa0bcc183868d14f60db436793ab0d36208c2ca9293035908de1428ee5281108ce07c9594845f5a8c98e422782923bc210fc5cf0c724a9cb0d42198c86259a108c0170e2507e61ed803083ab0f541e2888e837f1944b0d41a1850a12220ccc81d14ba0fbc45b4193ad36014c67d418f839603520c5c50d2b11060629994f882f702f42d341618eca112c40141298b824b0a093d69d0199048e25784ad0da5047e33590e0819b19a433380d4811f0144154404f86d619b2024c45305d100a6328931f0c661a5c027402181fe13d2005d54d092500260058e8d009215b4004802900161aa418580211d92012459686a3023e049c284808f2c0a2de2047c08f2afa0022047c0090616064c0144049804201242b485670a8a1c9c3fd808e809300241858021009200a400586a9250249bc35185cd16f1012601480091d920c2c00580210252048c918851129dd0086014800b0d5200241858ec92b862b3410f82270042092494a804902de21cc4708ded263a2272024c0490012188c566404980122b3400595c3005200842ba8009159a089cae194ab02c100260148561001205ec0248577019905ee2b980cc827700341da40cd82f6002409d822f019904ee004817b027603320bdc00b005200240c0822f044e15c40bd41818ade04ec5bc417b8422159c19f833c82774fec014412d85c22662014c02906664c1c005408fa312308a024c08f154d00a601485790091013e1b187df02750126024804f16f102ae13f825e809f15d4014404980524ef42ba8049001207cca79854726f901262b88029809e00a409680490156013c93f822f16162de2055c04f015600a20b5cb571f3904d6b038672824b02e403b40ab825a049411781350155049609a8009019a0124027818b063e4d4c024804f064a04940bd831e826b15cc024c16b009e4c1c09a8049009e188c93f41358092013c93f830b026a00242b7822f07820cc20b5c04f005101260278049005105763d2902c827719441328cde825b013c983411da95e3d4495741178996131c49940499d1a047408b80490a8a1fec0278009025a08cc066412d83e659d4151815d075a0d040cc8d9a809315a4024411d9d1a002402788010092045c0f985690ff615141dc9325015a005c0b541178ace012608b8049025a04ec7468009019a047402780090466060209dc12d022e013c9838009027603320c0d675067a0684149413b801204740c78129024608bc9eb412d809e045c0249307009e200400481f3067a05741d681990682024c19294ab1b95045e0279307022e013c1fa4049825a013c0c0831b061a0c3c09d80488303013c09d8181260e188a0c0c04f064904ee2b4804f260e04b409d831b0f0215bc004830f0dda0cc20bdc30d02f504ee096830f0dda0c3434d804f0012200417783a705ee4b72096c04f260e013c0c0883b027604d4096821903a904b6027813500122b2c5c581d503f2159c0f987fb0a8a06644cb88a705c209548014049825a012416541818ad204ee09d883b009e4c1c5bc413b830204a4091804f026a06fc93086a50a1e14ec351813b01861dbc55041bf8302013c09a8009023a0a4cb3a856f037d0756027831e837f06841514181809e0c82075ce3d1731032e6df8e5d1811023e5ad8a771e1a2dba027c333009e023c0938b790666013c0c5808f06320c74442408f809e0ccc047822f075102ae00480cc811f0ccc02783230d3e15dc2f28b7880af4ecc7ba404f8666023c05580eb009e015c2b48b7880af0c64113800b044650ac49892591dae1a7434b85d100ae4fa465a8fc111ee1c4c1b888350b26159498286cc809f023c199804f0012060405587270662089c49880cb2c1249620c0c56701d702ac393808f06660024027818106620024075819903e6089c49887fb0a8a30ca0c0c333022e002c04788bd0666013c05587270632089c004884f044650ac49892591c9a1a5c02b93e9033607547e08713037e32d41a682670b660d5415982dd03022d2c56a838112d22f3c5fe81d708aa3bca0c0c1810e861d641c192b1155906063e182411701013e055808f044e0ccc0048781009e03343c081168157023c11383230156159c18786ed066600242b48181042b0964a4741d58eda08540cd825f05d624ac1b980d10b2213820cdc2451c0e4f6a055c333011e089c56683230d3e50ac00480cd0d3e50ac2b7833f154d023e005833303aa023c0cd831d06320ec4055828b1bd64a0476b93ad046e0b4ca75810b1f82012412f951f145a151493a8803078e0e5a11bc6512c321b942b3868d04b20c149b0823722150a2e2b480ab8762066c18c831d001607540558deb2502043c32886e505032a3434640ab8012066c18e83190762) (q (ReplayFast.packedGroup 6 0x2fc70380090f02027413c82510bca1a5c2e886af08060c941a086f70a850d0634f88e31c0e091416c8781013a09e41a583410c2a27d44b689b914ba3f0a1a0ca4f12f222dc7e189c0864b29644ed8a4b09b6192c1af8378862f284430a89e2814b022c00483370492029435294710335090e23e81f3032e0dca077c9d314760b844ba40a58d7200240528a4725fa290452286151fea4fba052c00d011609341288009014a139c9bb880319a61a54347824509b200640178881148e4bf4352847d258603bc21483411469083e4eb81df146d03be28683e2814b022c0778e07014a040c35287e12586159c2e040a581de381c015800901160294991820f03e60c5c50d420f8d4a4b0c97e883d0a7a15b42e040ef801203bc106d425148d03be0778009001a022c19b86b904a2002497e86a5255e066c16c820d041e4b0c440824327de14f40db85c10896165490742438816150c88d921108be1d92077c08b049a0944081942525fa1a943f0853f07da16f41928802814b040c045c279066a093412480090a0614144bd839509f202943b3808a814b002412683350a0614141ca80ef108a068c5d280a509dd01e622d80790485141613c824d04920aaa281ce07041e09242f284ee89f3002419a813d144513be19a846485030a04277841f082e33a2277d03508623392270c54d0b2d06260c48e1485b74d5c16d44df8a9239842a242f38f7a496c946409f8b9e50dc14287cb0ef231f4143886f2d22027c17941a18b0a11b20c9c5cf20ea0a1455481a108c6064a26dc00913e108de83a823689af15dc7de44358f7a173c346843526ad13561af94bc899f0cd40f4446d8012279221ad251090615a477143f78baa48341739456867b4594a304125802a04920e9c08901d6519c0e9847308da0304068833c83a703ac34a855d03a50a064638cee83a70a042f281d30503519c34e85cf2aa60f4a0e9c0eb2146133ca3384b50ada10d42ac85e300b221b4047828101124ae4655825303a6070408483f7188d133e075868c896721bc1a9443581d61a3425a93050bc6159c86d40eb896652349ab844101d61abc3c084a921b6173c02c83a5011220542828b090407173c7308a1282eb456434740eb896652342e78e6126ae1e041408203044210d48f884ef0882110c20584a921b60224528856d091a05d4a7487fd099e456c075868b2b9d03ae084867b072a2134075902719c21fcc6e644cfabd61aac3e086b682eb05d43fe920e8407091c1019071117512cea4693570952436c2e783818ad206aa17bc4a309110a0614093ab0ca212cc9ab868d0d1e436c2ca88de8503519c2379553096a1b4a120c2410bc617442e79489089509069ab948480c30184040849f0e0105b648f824103b22af2075c0eb1ede3aaa075c15502b2323a031c92103b24f3455f40558d4a38f4075942480a315e4025c06305b6012c02c801b0372081402884eb283248940b740518aee018c16d805500a20a3c2b681b905ee4d1400d804b00b2021c140920d02de483c0b68c4327da282a0b7d2a10895059614086e48207002419b40638ae606e42058185040a021c17b9357078a211c08180631e0613bc26e84350882110c1478339268a07540b7920f279221040d481d10ada0a040b2868b0f79059633d90710ce20e04267861f0f721d54385816519a23e047c78db51f0a3e5425091ba899f364cb38878d02ca4b8c1d68f311e323da47b68d2a875b053c0a88cee87030e0430f95b287031ee4385816519a23e4a031c1b905ee4d5c102808700c607548ac83ad0d25018e17b81b90ea2021c1029357108e0f147ff868d0ca615b434a93d904aa023c41381a700c60424129838120b906e60dc90f90372119225ed33327ce1a32258c42727ce184a232c009148d0bde0cb95c4850318bc14041b985ee0a3cabe935708ca09540dc446580120bdc147957d0af215dc2e78ee326ae33e44558653252e15ccaea85430d6e0d7412992d108d50bde2b982f6851f081414791590eee571217bc2f705b6015402580170aee15e4622814128b2094caca80fd0a8611aa214c465082210ac67242f78d2a094c2b9842885b708140048238851730a45d28c0c823315ac2e79043050a50dc145828710de0b6c740885905ee0464a1744a79cea1002075c1cd01d5124e2f9900e8913038c15c84cc88ff107c30d42078b82081a23ec1c3038a509223cd32f07c2510c33b446b9932223423589ff02aa328a235c88d1f6e321a234cded098106ce0d98e9688cf109c83f861288cb40a420f8ce288c310c420b8d4a81db1a2c076445fa50e564a22cc3ed080e39b49744453ab1639140ab814b1959112605f80bd06e62a8221ed3fd0a3910be169817d29d5108605f912e883b0b3495741499ce633a40a48ef4882b37240ec81d715310ffe2038405018229e21fecea51d210fe61f6915f0d990fd6257867687cf17cc94d43d98056005c11c43c9942228543218a0c878f3be482590570d02401a09ac135295d0bbe2c182ee822f24a408b894e878732c499b421d843a0ab21e0c2672a710efe2bf826a814b029400b805110bd0ee6a7183d907910ece2e794108763173cae043ada49e18b441695a48753204cad043a78b9e5252191c61506450e5e14f90f4870716141c14387907e55dc2f143838b5a3e64a2e43818ada) (ReplayFast.packedGroup 6 0x56446784593997a564465245918356002494c85cd1419163e6ec8dd10a4a368a13bc1ab03821a5c27892990ae21a7c9f48053252e1744aff85cd107e012ca7a82d7054a1bb41da82770cf6163c2c8841f00de1fbc30f4591a06605347ae458f99ce32540a38cb289e306ac2f186970d5e170c278456187de05aa278c1ab0382178c00492991e4a0d6c16b876513c513ae2b7812e897725944a38455126d0f9e00489f28683571c2f241899f6a062480c42d7838215c416b85e50bd61744026856f07bd07060a284eb03820c9629f81ab8ade04aa0a2c2a50096538c0a294a1271e4d4487f84bb059e0b440d5867927f63c94a6b8cb904aa094c1e283250186072c0e881cf096622643cd41ab828a5284963857d0b221b14a5681aa828b15c40258b6b0b6e05142c7859125fa15cc7de83411956369415143418ae2012c5b585b7028a15cc7de8cd325fa164434a870f27ca0a8a0a2c5b700960c940a290f90d6e3b7c37f825306810516192814507cd0c9619280c70b410f9e025830f233d0516a11857107ce16dc00482a527f63c9437f81030ade04cc88f814487cf16e48514341861e1a3a192d42326d62062152c5c50b76171c0e042a3801a206c40288ef11220a8c46041c1864a1a320d5c04b0c7a22bc2b888ef112209ac460418b818a031c33c404b8ae233e402586950b9e178c3c0938f0ae615bc2e185c70316095c94b800902660a9a0c5c04b0d2a13c42e185cf271e1adc2f185730b8e15bc03b9609028b53cc750404b8b9e012c0a294a10bc6159c3a341458096173c2f1856f0355012eb4e87bd0ca632ac90687bd0b9e1e0431c82a504aa45643458009275e012c931831e80b330247518c911d3a0f9c74d404b8ca6173c2f18145162e1e04025865100b21adc0e081cf0ade0d0202cc0590a76278a02cc7810b9e178c02c969d0a8e57a4437818a82eb05d4b0d455d80561e62102c20505a11566040849f09cd152e2df81f485830b04858454583da079c0278dbd01a915060e186752c56158a29cce510be63902289d33f2c06069a230c71708c2472420f8d4e8a2308ac0c9450f8b9a178c37e8f9e8a1b1a5412a85e3170a0ebc0b74507805e006c11c450580122822281c67105b2189227ccc3b27ea350227bd0b722fd13be06181cb041e00c21a3c3472b71139e3ed88750e710af615082bd0cfe0252248c54d24a1114e34a82550bc91136a128544885f04240db4409801204ba1f1c6a5295e449c36740c986be03221b2c47d03ed0c5e3538546856308ac2f58abb0f02518c2bc8fbd2c0a0d9424882dd056200245068a1104ce283c31f95390f861f4418b868686cb12441594341825e151c63d42c9859249e219bc36905fa331cb0684af06ca56d407990a886670024526432b8a660cca194ca7d084d0c9600481c183820c7c34a831984a61ada0f7d45113e907060e085670ae615bc2b8863d03de3b7c3c085eb2bce17949fd94711f7a304494b831883df07042b9856f0ae2172c1ee8695059e4f4c181831f0d5e1adc97e8767025e376c0f7869b04b2109c00981c3069a2974229431f8ade284a18cc04d0d3e1f1c2178ae1125e2c1c58e8fd714dd07062b781c1271e0c6422841c18ae6172c0e093511bb507062b7938f0382113c18cc25924c6284a0e0c5cb0ae64e3c182830303de07042b7812f074610e493b833718f50b162c292832991083e34e869f023506de28c95d482d704f4056c40b015a0ffcabb84051cda00b437682c4815b3d943b387272c8240ec75f81531add02960db869481373e740b585cb0ae6376a03cc0ad00f2022e0048a0a80f302b40528009142a002404d82490f020c6403c80a50cde02b4045800d041e0dd452f8c50841f538c76b869f06264aea095c009142502b60048079049202b404d8079011615dc29e8251001215bc0f9820f003200ac09582a6841f0914069853d0aea4adc7ce40ada6e6291a04dc09b0aee01e4128824d26ee02b4052809b001a1a3c26e827905b2091433c8019005600bc624856d151906de2f584411dbd026e03c824d26ee09441248009041e026c05684410bd6282a056c69305b2220412281b70895026e004809b041e01e412693770116094412486af0d2e179405684eb03e604bc18f927514c611aa18fc4eb03e604bc46182a78dda11aa107c09b04f201e412680a504a2002429e92bd0d2e02b426e820f089a15a434792510c723b0a107c59b07d632c421e40ad8d262204227409b8012291c004807904924dcc5094079849a0944124800900f227cca9b8a4714ae43e42f285d12b56284c00489110f02578c55d8a031f7a02b44bd872f0136024c20f8c0e80f30294045824d0492002403c82a7041e0f8c522420f8492093404580a500f20a9c12880091576538c12280d3017e1e0427b856f0cde02741228e07017e033c06981f7080e0c941e3820f0c2a272c0ef89e8854f002415385e50bd61a542e9929907ae108412242a79492275450d835f027a1b843f394310d7d01e6052808b049a0944124834100120f8c522845b0d1e002452489d506be09e4006823b0c7a0b649ef82450fce0064015802f11c61d1409895ab06560ca415389bf026e55ec18f840900f225da22dc00913d50f8e4f5861514810d0612485eb0492238c12282d9049a1a3c124808b014a238c12282d901a6))))) (q (q (q (ReplayFast.packedGroup 6 0x12ee181968d18e5031622386948113021c04480c5018e1f7204bc18d1cd2404c80b8dcb1f0e025c8084149831a12ec497893712a213148cd405780ae05222dec10303e601c480c45b5a6920aca1d6d5b3075a16d22dcc6cb29610e461c8962d0731043e4a28585021d045608a83370d4516de05f934c8b6b32ec0ac8efa80bf017cb2944278f8e55dc21345ad880a101c0178a948a5314cc294441d904e344a090c0090149043e2bf8948821b00ac090810d021d0b3e167841c8b4f11f498845a588fa590a2c9c6a515f105c60b8898311f5152e01d93708a1f143c07280df18cd143e67480d91ba914362c7961d053a3fcc7fb85251dcd13562b58596876700244e5436186c24cac3f587ab03010b262e7863507660f841644435814a1324214c533154907fe4038bda81d70adc0ff90f6815b02ac2a1409f813e02b407543f78b9a0fda1c3c6a70d5a0e1c58b4413827a3bc21eec42908250cf60e2854a85fb034417e433782261bb2149c02b052508fe34b823e85fb034c888427da9c608aca16949905f235947c5927081473ef41158577014508de11187072b063e2ca4c417582ea1e0208cc5cf2d3a1de483a8a5102325a7a0b5d6052c1a331c11182fd0f420ac40b59683046a08dcac181b8846f088cb0282b102d60bf4b4187a1198e583425788db16a506e600b84af05fa589413e93f11c1905aeb068cc7095e1e842108c4524fa164cb12924d066e0df2099c51b026503be28a83dc815b0da411b40a5946a029451b9605015902ae2868db8814b28f4077816b260e17b40568079146a029451d861513d209fc28240a5a85a08ac17c80a5015505ae0778a35147a28fc2f680ad2b060274325816b147618544f494630b5905ae115958305f21c1c05289a105625652077ca3d01de27a450c83ef0bda05aa077c50504fe28d2075c579023102b60568a3b067a28dc0dc89d301de135451e843513d203ac97e44d5819228fa21ac33d146e28641f780ad147618540b541b9837202b451d833d146e27a430a84d4837328f47a480eb8a7a1412056c50f13a602b451a8435147a202c51f81b901d60b74b4a8a1881d74d5c2e78695288e120c27a957b01d506e651e850f13a602b451a87810b9e10d44058a3f05d218cc0dc863d121a5422287c0ad147a28d42e787fd0f0210d419e867106060cd48518263028b03e40a244d58ac2286221aca3d015a202c19e843506063d2419a8695088e4cea21aca19147e274c2d2835f121a22d43ad874525610cf641b833d11660cf451e80ad0cc24abc1aa93ff13a603bc50c813d2d250cf651a80ad26ae0cf41e88504867b02b419e8a3b0c9e10d219ec0ad147a143c4e98a3f12ea0b8419e863d09a9143e9ff8a3c899f1a9c78a850e87ef1a9c96c85e6815b28d42678a3f013a0fdc51d8a3d015a4ffc0778b9113a5133e51e80ad25fa4c1c4b0866b0a1d02b651b8a3d07ee28ec50c84cf066a274c07780c9027a28fc97e80ad16621412267ca3707ee28ec04e863f147a4c1c3378c4c87ef28f42678a37146a0fdc28244cf946a141451e94e305a217b404e8975106e09fcaf495e313d212f450c813d07de16d413685a7032e133c43789d303e62434778811125f20d4a2daca19027a20dc790910102224be48b78335221e12cc95945b390c643e2056c61507de02b22d6c505147e27e404e8a19055215a451345a7801226f22d2c5770a09168620195772a81167e35386b10dfe3c947cf843707461a22286c3cf28d6138c286459385fa356466340a39f7a0be405280a28b2331d42088c768a73255430a895680df036484a806e882740ec818841319dd13c65da8c5c89d722fca8743f784fe09da1cdc6a70fc10b5e29f8f48854f193c1fb42a58ada3ef213bc5cd0d4e179479292d90492234a0e0c76725f20e52025c56700950516929911f0bd5014e8ea91431aa2472c864849f0911012e0e081ab054e15bc02985e509e207042b885030b26012ca7a83410b420f7c1cd859104ee0b5c0a282a50cf60024275859f0a72185c3db87690b4a107c64a8c9b0fae320a2d2c3e911a204f47b445398be614e4732814d1911167e236841f192a32242f985a68b2707040d580530bca0a9c28181c1035613c415282d70ae216842cf82a70b2209dc236841f2a9616942f985ef0b26051c66c459f84ee167c1f785a5838206ac15380091419167e0e0800913c516462b884f105ae070415285910ade167a2d0d2970dd9167e94b86ed07690a9e2b882a684ef06ac2b881c104ee0a9e37f853b2ac509de27882d7038215c415285910ade4a5c15381c106b6164413b859f00a6179412986c28b3f0b5c152900f02a634ea2c8c00909d715cc275427785ae07041ad857109e20a942b78c931cde4a5c376859e80a715c427881ab03824a6494b86ed04ee13c40d592990ae21a7c0e0869727d2014c2e895ff0b9a20fc2e982d7028a0a9402583b50b2230242d085a51936320c29285a70be617bc6449591193d169e5d68b9308aa2cca2d2c67b10ad16866498e6f0b3f05347234591854a0b5c2e681c1107e1644113859da3fe3392113c153044d1646152857103820b5c0d584f125321744aff869f0d2e4fa402983b50cf616440a9841f0fe60eaa2c8c2a50ae2070416b81ab0ba6173427892990ba257fc1da85910be617bc2c9814719b2) (ReplayFast.packedGroup 6 0x91e050827c841702840f441f987a6519c2b241e98102526417c822b04160992050c0a1285505e60bc924281433ef434f81e920c2174411180a1111d07a60c88081038e17340c8869f15021c1a0c8c2a528561a7c34b906104d60644368837120160bfc34a80f3285106460258190831f063c0e5881883631a3c36791a30d9906466fb8598831721ac69b4189ad3a062a0b1c1d902c60caa0bfc5cf2d3e0a141748ccd1dc505ae0048a1c82930cd40f440ad881e0c2a051c0a3009602b40a4416584a20fda0a4c00904ea284c0788505029214bc14a9260829300240ef897113ee28443a7875f27c103c60788504815b02b497e40f183be002497e916f0a864b1c1b28c17027a281206ac00b0255020e13580d5115e1a3c16686ce80f7072c1a9400b8aea0594004804b001606c407881492a9a5a0caf4846f00f6005401280c303ee4d54041407b80f603c40a493730aea059434785690d2a3c0c73087352d0606c4005804b0aee07cc45795bb2bd21304730937307a20024af1889b05fa05fc9ad8517032249d41258c3b12220ccc0388493031105262b480f10d2a15d4025959501f21a3c32f81490bca174c2c64149809603c434a857508be565407c80bd01721a3c31e807b2bd206c40b2800b2bc6538c40781490d4617840b5854908cd05264378b9881e301ec02595e904d603c4add83d126e613045c280f78d161b3c36681d1112d03c62b48577029215d4025807b04d6008434686570c7a05940d8816b0a920ca407b9602811f023c078925f0bd505262b48575009601ec13580210d1a06c40b295e908de10041518281010618f40b581650aea57a403d826b08de012c0108da50d1a4d0c0a48b1702fe095422988e50bd6174c39a8d8f03f1020e0418569048d0a8e025807b04d6002c20e85770e990a0600581b1020509ae32e924927a1091e04281a7054508ce02b83b5050210c420b91ff192506c62bb807b0d5e4c1c5b692bd150e15d40b2800b009619ec35c81f30ad2145428b85eb040a140c12b94ab06da565405e80d7250e2a8497c8233076a06c4236826b08c506c60f983dd02e206c4123436d84a64c1a17ec8e71b1e22ba143c3db2bd2012c94882532bca21ba135c57f082a14344c44247848e128c20f84111a1634742f9807e848f091c135829d0b2210ac710426ba28a10ac69642479a3e10ac88c423383e604fc90183dd02e208cc8908e2b053a454a119c41f0822358209fc1f308da105467690530fe6163a03dc6a90d4a059419986971cc25254af485e30bca12f41db856929ea01ec347868d04a6091a03dc6a90d4a1b1c02583330c7a05ac32e867b001201ec25f813f24fa28c41198b3517664d043bd92f2846705ac04e83ef140609ac24088cd09da153c2c3914f238e139c819416b82d611b2005c569001507362f2804b04aa08cc229400b839a012c1b5800b02ca0a1c1e883d700963adc85183030d8e311446c8394839b15a4241836909060db400583d702ca012c1b5828707a2073417e83070d2a03e428d92bf25ee152423542fd81aa22bc17e868c8907002c1e8804b07ae1b4422f90a2850f0214a8e968c839b073405c80c70ad2370c2d541cd9c121a3c34a865f262905d61b48286801715a40b28eb70cba012c1b5943d02ea15dc0df8f250016370c3488575214603e42f585e30d3a073428e92bf0a91073695f81912675002e2ba81bf00961b4475b857721461a2c005845e837f1a5c2f14175a1321a6c434416582ea583ca3381bf26ae0f5c2b4816482eb00240df81750f0201440974175ac1e519c328960f0b9e5a743c085e30d1a18240ba96192572120c2548f8d195607340e946098bc64944346436b819e034c1b5865f2109181e5b2864116cd180e0048a14848f091c34584f880f71a5412a8253162d017e03d805e89cf01ec27341bd80f606f2300c07b11e917fe03d91d68bfb01ec603401180f600422fdc07b0ec517e603d92ca8bef17cc30c88d10f6e003c97088d684db2d1c4c9826d14e517a64f08a008b83234c12685c08bcf33f496245db8392072ca1245c18d4a1cda14bc9810b820a5a2e5c4f52b264882296c7890e8204f429692b08b934b041df45c786924e722dfc00913a10bb6004809c8373197c176868e80175534348800b035a06e46e1857b072a398434b85aa8373553434887a12c1a331c11188db037208d2005cdc50015155e34d90990e221aa41b486730da637dc84244eb801228c2231c3bf001228c423184ad8012281a231cad90012279a1dfc00914650e2614e82a120c90a7e44a894b053e41ba1c0c03b07110b6e16d8730863b46cc2f991948593141459384c916cd0a5697e8102831f12b40c7409394062444049897a832308841158295063a52ac6588473013a280c4888a31138e37d44bd416b95c22c1c58e83bf161d027e18e851b025d0206025816a80fb0a1404f82c880f701f4040807b0e2a4aac2ab8009070220ca03dc00900f6118c410407b89d601f403d819100121fd20c8c1d7032113ae0048577105112ee9b084f888c7118c25d8f490a7614fc011882888c704841c0800910660204275882e870300242b48828851f173c2f1828f2b5a118c1c044bb8012210a1b3d57d00a2586a13ac009139907a618184bb0b7e1a54a6083671c5e03f40f8827503d116fe71785c72145)) (q (ReplayFast.packedGroup 6 0x1443c085eb05c607cc733932f06ca55f40d181c30ada02a4048405180a60164018859f060605fc02582530d624c1c34b85e300c202ac22081f3265e01442b6821f269d0186029830300b200c4129930702361ac434c830502fe012c0308173051e04fc0fc4173a9d204fe2b6942080c3014c02c82530d621a5c0258061292a150a08dc1c32ab501860298253260e0954a7182f10b3e0914181817f009619ec047806106ea02460cc809080c3014c0bf82530d621a5c2f1805900620c0c02580610d1a1d1c0d781f280c3012c5af83672511016618c8ede80630164029830301b6043caad81c901860dd41788e7729c60184af195e9101e21bc01885170235018602c80db00c1043e0bf804b021e4bf206dc59f00a60c0c025827f25f203c4055827f00a60c0c0e3955b06ea030c0e4889b01b602a476f40db8012014c0bf82530d621a5caf585e3025e01442b6821f2af902a63c085eb08824d3a02cd4e300a60bc42cf8245060a0c0c004817f009619eca12805904a64ebc12c87811dbe17ac2e882d1027e102c6dc853d08820f5405481d30d1a4d3c0c4820901b615b40bc89d902e614142cf868d061e4bdc9a78495081619ec02b83b50b52187c28783ab0f5a1fcc67085ff19b1036ea12830f25ee102c00480db2802429c0b940db8816042c06d4173909a09f206dd42507d20ed430f87b90f6e1eb437a87690f0a05cc3ff80570be6134c7f18cd901b62d243e64173a84a09f40048a1502870d7c13a413f82fe538c029805904a61e0416893af0d3e17ac76f8259284a0fa4178859f048a0c14181804b0cf6150caf1851907ae02a42b48091033215dc1a98111027e08cc5af814302e63df419390ec82e70fa420f809682870fa43ff83b5083e050a04bc1430ffe393a048c3e901210166a71805300961ac435b86970682179412a809700b205ca048c1d508c22d7c1bc80ad0ffe02420eac9ef04f906be025805105d2065a0b9c5430dda4aa44a940a3836e4f1204bc0530d621a5c2f282550bc60d0435b83e9060a0c0c0bf804b0a7a1464a4a80a903a64f2c08892f706ba311458b8415012d02466a9841f23cd016601286b10d2e178c02985e504aa085c1a086b729c60bc42cf8245060a0c0c00482dd02fe012c048840b0156110405481d30d1a028c0ea812f07d24f2c0888c3b012e01640b68153063a17cc57140a380a61ac434b85e504aa5094a7182f10b3e09140bf867b2b9a56b4187867925ee12543cd8953187638142fb40918d6e0186025854280a71a540298061088e0512030c05300c21a5421d868f095e1c8c79285a080c3014c34a868f0fb24ce419a806128ce02440b994890ca2028a0b9c05300c202440258f528147012caca957b03a5024634a937708820902030c0530fb24ce419a852f0d2a12fc0bf804b01224d5c11b853d00c255f4051884d035d028e029853d014503c6078827480c308dc029853d2d061a3c34a87d929c64ce419a809126ae05cc2f1869f0d3a0024aa485eb0d5a04bc030916f076a003493688af0bb6046a030c00900a608dc29e87d9267204bc0bf80910bd61a549bb8f0308161a3c19a935702e60814257804b0cf60c3c33c92f7056a0a0413a850503be0ed403083aa8503012c19a80530a5e1a5425f81ae846f1f64048935700a61a3c0bf804b0a86002c4d081f78aea56520d7c27502b61412048c0530d2a11040bf804b26721ab404887812b5a150c2ba828682e74c442d3830e8123014c34a84410d1e12bc0bf804b0122108433c810f8016150a048c0530d2a110402583d70a85014e34a868f095e05fc025867b1dbe1bfc7a486af0d6e4bf412b86970bc626a42cd8091040a56d418789a10cf2232c97b81f7056a014c08795950aea1d72087c40b03660eb430f87b70f5a1da439e806101b61f6c6d4814d18dd036e2c78dd12c42374a030c61f0f5a1cf43f9806119b633748e9904680c31cf40d787db01b634bc0308d2c80a71a5437f86af0d2e178c2cd86b71dbe095c34792fd01220c3c97b9671009626847a481f7119612bcada817f1352092433d8a6b00a656cc087840b0fe634cc6758d750ab235aa087c68f0dfe4bf4048804b13421a5435786970bc6122caca40918d2a1bfc35786970bc6166c35b92fd0d1e062476f823104ae002402587fd046e0a5404887270c9a00b414085750ad24c541d690a72be2106c2198d6c812308dc35786970ffa1a5437f92fd0d1e062476f86b704ae012c04885750549024611b86af0d2e1ff434a86ff0d6e4bf434781891dbe095c02582a5052a1adc76f82570d2a1bfc35786970bc6166c02582370eba57c4a71868f02fe0ec43fe89a925fa06241248f49077215ac26c85790ffe05cc0f98ed30122043c4a282ef12850a5611b86af0d2e1ff42f192fd0d1e1bfc0c486b71dbe095c34a804b052a122c152cc45262a0a8e97b846a852b08dc34a86ff0d5e1a5c2f1859b02fe26a497e8edf04621adc12b8f490012012c33d87270c9a00b414085770ad204fe4f7813e85030f7c2bc812e846f1abc34b87fd25fa1a3c37f81891dbe08c435b8f49001205fc9bb827f20a2226c11b8173050204bc028966e85031abc34d869902364be4a74427d9c3a354c3f991e6846f05fc1ba81d32b59014e02991e282ff135c11b817f0b9e02820bfc5e301425a740bf84870ef1) (q (ReplayFast.packedGroup 6 0x14ec00485710b8a558c7298a870466013412b95e6839f073c97e41e58b864bf20f1d087054238820eaccc90a9e356a0e7c53b0115072629c801c835f1d9400e41ada29a105c8a241a38032005c00d8181062a3ad20d0c56d00cd066600489ce832715442d84183820601c40f990168303006400d85de827321bcac44129a41a193c31294e0824f19443664097a27a22ea033c129003a049c04b84eb030200c455a8067156618542b08aaa80cf13ac37f813900ce04a441e4181824e025c558417f8c8613f20bcd3bb003904a6205846309d6019c0bc827f02fe15e47a4853f025213ac7a4852f0062060428282c905890606275803103022d8c3218b66830318f427580310d4e0bcc303417f89d605e413f809704e905e604b84eb15623d2429e8b60812f002450384eb145200c45178179014a05fc00e8a170a76025a0bcca17027a05fc00e84eb145200c451780670b46132c0bc86a50af22d642798c2082ff28a4275827f140d05e61df835f153e285a0b9c615003905a60ef81e4827f14dc00e41398ae6019a099c4c70039019e00480670ade281a04bc13d0a6a102c3578f7b0d4e185451540678012019c27580311451019e0048a2f00ce049c2df40678242025c004890b1376076c50b836108c6132c298835700cd025e00480a5026613ac0048139013a025c093800913a2270c50b4097801228bc09389d1077e118c2658a2925fa1444297809712e504e609984eb024e00244e88a2f03b628a4503827f003a132c09c838500ce1d5c297924b25fa55941df4139824e00244e8835506be0efca12857d0852285a099c0091215049e0048a311e92049c29d84ac824f04a409385c88253002450b41278242161435c8597027a0cd49d48f40823700244ea411980122922087c5f3066503c630290d1005e100a06dc0fb03e9022610c8962803b00241f3808913da00741cd89e2803b0f9c06d93ff0766002407889f50242077c0d0801c81e30f9c40180310d4a036c79287d912c2463c47592d881b700244f6808981b60224011857513c5036e08780f10c96022401183e71e92046c06d85ed08b600c433789e30a76049a078c0890046046c04e40898232136c06d8089021e00240f789cb08f62412044c11b05da046c06d85ed01e202243378009021e192c2bc8573024f13cc0668c5a81130be4a0f87070ae612bc4d093931b6213d203ec08920ea01f208dc0f12b06116a08cc3e70062116a087c0db001227d2078c3e708b600c426d80f1021e0b8406d8009019227d2087c00912d903c61d9802313c60ecc01180db13ea0f9c7a4853b014a11b422d803109b655ac3f587ab030215dc48240db87ce200c35285ed29c6066c2368a8716b204f460c8c270be63072066c5e9014902b6b028edd07820cca054c0810446082c0c9811926ad00463c38010812f0b842aa408f8d4a04aa032c1290335013e02792c10355013e0328577069207c407e90a3250a013c032856906d2155c2d54065a58204aa027c08f27fe023c35486610d9e0e2c3fb8e0900ca013c2618e5b0a8a00240528a0314ae1324625408f815215b404b80a903d60e2c0568ddf03c6033404740a9815a025c1c58ddf0152079c06685bb0da502a605680970ece0cd41c5800903e24a140e293ab203602a2056c0970ece0cd41c7800903da03f472d80a99446295c0528a03099204f4610409780124c1c0548781012e080cb47409780124c1c05494e311764d5cb4e8333035a098c180838d0ece02b433381271142078c0f3817b012e31ec7ce8132815b12ec3de40ab912a0a7c6ee8dfc81534c1c2324061896a018204bc44d10c61522048d5190da1023e36786d3210a09a411f4061801208bc23a405990125112018c009009605fc018800b258203c2018c0310096016409c92290c92206202cc0590062073c0e580c329c6012c13f889b0b2e005c016856d025e13bcaf58ae480b300c4068859f0096135401881690aa6012c27a80212b91014e05690ce80a34cbc8ad403180a60164178830329c605fc025867b0b3e09140188051081602ac04780910f0217942f58437088a11043468061260a2d7406d80a9061e071c99792f7012e484c8e78d6f21b241ec300909081b7014406d9424812f187c3d68785012e33942698d68812f187c3aa86f10fe641343a98de08123014c0bf80510156023c205803100b219ec12982550d621a5c2f184371a76465c3f98e0a80a3014c02c8051009620c2030c3a9243635b43f98e2a80a30144087859f06b600c4a71805305e2091402c8305060605fc02585432bc601dc0308b5f01224bdc2ba8c44812302443ff8b051ece094c2f58519076a025c1138eb2812335b47b1814d207101860298305009601642a195e300ee043c2cf835b00621a3403082530f0217ac187851925ee08cc23689ef027a3d8a030c0530606167c182804b00b2150caf18077021e0d6c018852f05ba05fc35886970bc6525428c808f279604441ae82df070e249c0c1405180c2014c182817f060601642cf805104a61ac434b85e301220954087835b0062012c8ca838713dd02465af8fcc80c3014c181830500b2167c02882530d621a5c087804b265e150c9a7949509e90146087859f00961e042f5932f0a864d3c1eb84f48063538c02982f10b3e091402c8305060605fc025867b0062) (ReplayFast.packedGroup 6 0x34a201dc20101ce17e417292eb0e7a115c98c8d791192359a000c0e100de000415f820100fe4dc42fc92eb0076115c0a68f5480ff03840a68f311e563cb424f84cc8003000438290f280034dc4000803b223a17cc88c406f80de01fc062963d0076053478740c5829a3c2203fc2b7058101be0a68f0680db01b4062806f057e031442a80e5064e01fa072cee91e2e3bba062cfeb1fbe3f647ee82bb1e2d01fe80e8f171ff501be7f6854b1fe101b666c8ca3064e338201bc03700da339c65f854f19d901b60368d6d1a6a34546bb8d8901ce127c5684037853202e4104867b006e01bc07080e500fe031487d914b1e5e45747d482bf040200ec083827081cb039485a8f9b0a9e42ca072c0c521a642b487682b71e2d0316004806d014901be037807f1fd23e042a78fe280ff4dc4000803b0be60eea037d0072c3a3f6402ac5f302d500de14c8209001219ec02a82af034a00dc0378fe126e23ff201bc03b006e3ab2037c009014a01b486b937122a501b62bf81df0331015609780a71a4a0b7c03780a51c5637442bf891a8087082401486a50d5e06b42a14011a83e003e06280290d4a1abc00480b9006207a40d680bb039e0d8c0328209036e112433d825f0a8601541b282cf08160f8c32e806116be164c09881a90bb60394260816f008659c4461847700fe08741168011001e03a466c81fd19ad003e00785fd09a21e0c3b9806d04de329c66d8147191501fe1048029006207a40db81ad0176112400480b90d4a073c357854300ca097c16783e316be04c407284c102de010c461836500aa01fa072c0290d4a002472f894d0895010e0148209036e07a435281ad0172019400480310176073c12f82cf07c619742c985db03521abc2a18b5f02620184205844906ca01541b1867b098205bc28480430d460c5400c81fb07ca11dc008807f81ca015c23b8029036e1a9435780552ce208240f481ad0172019400480310176073c12f82cf07c619742c981a90a862d7c0988061081611241b283630cf601fc24c81ea80ff11dc205867b00fe436482d90d511ba125c84d407f88ee102c33d807f092e07b203fc5fd09a20afc3c2912320ca4c5c46e4011ace20042021c029036e1a94357805501721304b3881ad0412150c0f48065001200c405d81cf04be0b3c1f18b5f02de19742c985db035204c4030840b08920d941b1867b0302177c1f281fb08ee081c008c21d045a00446728d1f1a1a03a415f85fc802300446bc8d2119ce343c2f980e900fd00461d0822f19b233046798c8901d20414021801109a108be11785f3076908beb28877125fe4b543c288cf272108b66918d111ae6333c64b8cff1b0235a41d0810500860cba10ec21d1ae6127c6b4421d8932125c6b342078cf60824014803103d206dc0d680bb0892002405c86a5039e1abc2a1806504be0b3c1f18b5f026213040b7818107ca11dc030840b06ca01541b180e503d6015c24c849721aa07b67ae8e85064e16e48e340e581ca015a0f5c1eb03da13443c287ad0c3e0ed20f6d09d20d2417c84782bf099907ae3a986f10f0e134402b41cf840e141c1ec83150bbe3ad2062c0290d4a1ac410486af035a150c12c80c4835b06dc0f480290d4a08240d685ab08fa3d1c5cc41ad80521a94358821d0a2a06dc01480b90d4a4af40f4820903da2a842ed9425250e2a1c0f5801d283e1d940e7825904ae4cfc28981ac843b4bf401441ed80521a9435785150052202c0db912d01721a9495e8a87003a07a4104822d04b2049412b933f00ee006400b801b0eda0874adf85130aea172c0f641ad835a05c2116c029036e44b405c86a5257a2a1c018820902c207ae2ba85ca836f4b04014413190161a9401880b9001249ac0db946d02dd049e00490df03d604c4093825e83d300a435281e9257a00c404541e980521a940f486ae84274b0c0cd41e9841220c2093c019033502ee405802983d20bb4117802901761a5c11640bbac2e084c09380bb19bd049eb0b82890ca218cc2b581270d92157cb314127824e02ee2b4808e805308bc0f482ed0ca202ec0f482ed25160824014830306d60c342ba808e805307a41768751045e07a41768485005108be0f486d705d907a60048a13001207a4113c00b148d07a6004862103d2291a10fc0b904f2585c34b85dd033507be93a81ee823f02e4a71930e817302e410f40c7a0ca378414e90728173089c06388d30172179c655824d023d089e05c80c70d524af4004882a818f002442288b2817322cc1138657041202e406384f50d19089e459821f00122fbc2e08844843f195c3474209809a082210cc4c50039082e105949908c9085e1b8808f0105082e14280a108c9082602584648103020423242038ad216ba0fcc577048d07d6b02833283e313fc03341ef896200720ced409069e156c2ed819d02f907b60d68171039d069e1578347034d07ae935964483cf15a403341e586d20d3a0f1c38522761d5a0d6c1e5035a108c2068e2d21220a848aa41ad835a078c20b8e270542422a0f2c1e503ce10448a49089054238920f3d167213a0a8471b41e59c524544150908e839f073c81a904b082240b20e7c1cf2062105c81441cf8846103481d404d839e013497e86a503ca14fc00e81e70eca09dc1fc41e7839e013498382570bd501360e7930725fa45bc0f2853f003a)))) (q (q (ReplayFast.packedGroup 6 0x162027c35f06fe1ae407b83330ade166c006810508ca0f6c1e583d702061084622837b29c6074c1228053095e013c33c85cf02720f32082c0f707a2291a080cf490ade00c400084bf0012275452480a514360d7c29440f781ee00c42b7800924a6040400089d5149202940b48a1a81fb04f47c440f78ade1eec2b7810301fa110c2ba844102f64adc97e8f4906f64bdc3be80f682070f445364101866a4cea07ec67b0ade03f40b984f307ae002452040fd8ade166c221844107a24bf433d8f490aea05ec95b837b0cf60fd425f811b00120464520835f01fa05fc03c82dd115103f6029835f023103de5f98ac906be06ca079c0c5235103c62a383170d6103b6a76850117d103a620583bc81cf102c30d40e58816187a06dc40b07e5035620583f0803b103400e40c7882e0072062c419003902ee212801c817310c400e40ad883e0072054c42d0039028e211801c8143104400e408f88560072043c4cb00390216219801c810714d400e407f87de007203ec54d08e101ee2a6847280a3575c028407188424c52037c55d021901b6000892a80cf01342d24065807e0af201ec04b007901860008134809f00045a94049800258a2021d5d7048500f601884de807717cc23f402f948e07d450980290002295c01782ed0ade288c0528323270a0072017c511148d00a6523802914ae58140174029815200a2017c0290076296c33d807d06660bb43218a03108a288c1548067005e1fa46028567014900be32182a900ce08ac3da87bf287e54e400e8267113615b410840298052159c4e38a5b014a00f40178910807b15b4014ca5b00ce284c01e8a57005215bc052403d9426019c4e38a5b0102012c0fc85b313ba029448883590b06076c0f1403b8ae200ec52b8a5b014a00a40338569142500ee01d81f9142500ee1d38a12806f13245014029aa9e244401489c7005f0d8451140298052277401782ed0b0655543f287c3015900be28884648053160c48881db142615d450184c91f420bb452382850092064a013c00105f60024488809313ba076c6d280db16e2375200ac0931825002e063800b1be60a6c700400b87120e5a000c00b0001003e1ee801c8017002c007941e8017002400586a500750046213801c8017003c013869f0d2a002c12c82550d621794232400b8412003c3a8819704d61a5401480110016003c135868d01720052008c74d0839002e0078695060a02e401386a104260c4c18882090ea2065c01786b104c2002c9e592e501060044232400b80120c6c00591a0805f00a408180090412003c3a88197005e42ec0138313051a1a54182868d0622506401e86cb2a5200dc457403d8276010a017c027001e1a5434f93af060a09ac05c8161005e5a1c021402f82c202e41f6853d011500a600786950f2e1d441b4951d2a260c1ca94818e804f003c3a88027283209ac34a9061060a32ac021837100f5009ea71800f0d2a009c104800f0ea2065c05c83050606010c2348029005e093c12c86b100e216f40f98c3b021e403a017c02b0012058488d802f089e0cf408180a28053009c0218209001e1d440cb85750d1a085c014402f805e006401e911a80871b343688371115d00a601780190696040443640159f3a0ca400e400f802a003c05c820904f2087c0cb80290f2e066c00c802f062205d4021837105060d32021c0b90336009c0d8826b023e082404184d9241e236407c801d01e2446c0214029801e087c05c82790d360054104808f032e334c122802b006e0d442b4817c802b003c05c80150d360a4c76b4015837200a400780b903621a2c13c86710555003e1048009002a13940509403002a003c1b880d1041201842ba8c4500ca1a2c02780f680cb08241b884e500120284347820d00121b1495e8a4680c30024104800f06e20054272949301a2030c05c808f0d9e1b4434585951bee15ec9bb848f09160acc2038229110d005600783710186005434581b1009f1b4c34d8df6802b003c1b880cf2c3200542ed8cc2806f0dc40678cc30396502200ac00f2c320dc40678cc3039650242e380cf0e620992007c209001e034c32f879706de023c44b86d2801f082400a920f09b200dc027800f03220184aca80fd01f20194232801d0172082435286af284a0fb403680ef008501b6104856d15410196104959501e60acc15785b50d1e03e407e8191003a02e4363820b06862a1c03280430aee069c935812680cb5924470406181da082a027d6190dca03fc53d403786d2013c9ce8123103d003e01b801509b208240cb920f2512003c07685cb018200c40048209032e02e412f82c70a0e100c018801d0412010e48e83dc801f003c232403b844e023a01bc209002a1364907800901f222bcac985cb0d9a1a5c0e68a46802b00240148015108a1a943578447024900a6004819106750056043808503ca002400a8b5f0022119435286af295e09cc41540118012004200ac015004e002412f8239002300c4422400f80620352000c0b90412002433d802900621a940f48067036e06b405d844900ca068c08e865f0cba01842c981a908fa176c97282970d5e003c14c801127c61a2c021840b088e138c2209671014a00dc0e8806d000200ec6828d0d1a06343c07382b700dd00eeb3893dd0076346468f8d2101ce01be24f85f8807759c401d8ca9064e) (q (ReplayFast.packedGroup 6 0x13cc08f80cd0205024e00a8081066a024c97c93cb002a145c7a44093802a5334040c01501264afc34b869b066a4ffc2bb8f490a7a008c7809285080e037c9b7838d29360c0c27d834d02f2005433a9285260e19dc7c1949b03ce4dbc27d84071dc2093c2ba8019003657340ee8635010213e407b8a4b010e07fa06fc0150aee3c0433a93ff066a0e442b14093802a4ffc19a85771e020bd47b885410e3d023604680910126037c0478139199d037e8fa854f1f7d024e05c80a303a9024604880b901463582048cd7f011e47ea046c119077602ec0b74081a31a46ac00e919880d301a4027c0f3009e465a034cd451a7601bc0794053aaee39b4029917280b317b433d84f726c210dc4be843f22ee45cc0c5917880a702ec8bc404f81724642024c0a1011e34ea01ec17529d500a62998504802300547a485750ade15dc0f386b70d5e4bf435384e103e6013c0148011097e009c95b83f516e2247401e804900a615fc8524053a0a6401433f9054809300547a481f30092162461a404980922f9a01ec19902d600f45dc8b9f06be014a01ec03d0c862eaa01ec12d2011004600a86af0aee3d242b781f30d4e016400884511f3a146c01e4059802a1abc35b869700121e7450d856f014a00542bb8f490ade07cc0f392fd09c22474024404f802a1adc02c8695009e0964008404f802a016434a86b704b2013a02cc1010029014e02c8baa809f005435786a70d1a113c25c8f9c80972e6404893a7183d0126299857f209d00a601480151e9215bc0f9851b03ce15d497e84e10092494c248806f075a3b4c088812302ae0462024c0150d5e1a9c7a481f3006e00447ce803d81a20a8a01bc1e128a900a600a85770aea002401783c300521abc353821503dd00be35b80148053005412b86af0d4e07ba013c01504fe00c42794011802a1abc3538010802b119400a800900520ac4013402980520056004802f13ba04ac0f3812b00d200542bb802708ca012c07684e11446280c52d8093006e30544568f24802b0054034802708ca04ac5118a0314b6295c7e982ed024a08949ab8093007a0f4406f4037804e119402580ed09c20ccc01b950705d900de23283330256218c3fc807f18a50056034897b004e00bc232812b1446280c52d8589006e295c1708fd305da218c092811b012608946068c15002a0bec46f40379446296c2c484650096138462f402f825600dc08e800900520024523802f00920024092812b29fa013ca5595bb09e6023400a404fa7f600ba024c06908ca04ac01795bb0b9a3c940e68eb721461964622927d007a152497b83ac805f0024523804f00d200bc181812b0102000408e80092bc6012475b90a3291a57a41028f0303122684187959509ba19242bb8fa703ce03b40498052805f04ac01780378aea009a017c11d009e0ccc0048069005e14bc52b8a2314b6029401b8382805f19bc5fc802f144614cc052402f805e03b4270923880d315d4095404f825604a40958575009e04742a4806909e6023462c404f804e002409583030aee04742a480690d561194af185cf0bc6428c0a294472cca013c93e8ed28253218c232405385da37e40948e32804f04ac01380091445009e0c08027001215dc488816303cd009e013802f83ce04aa013c009004e0494488402780a600bc0c085a3030a0004004897b14ae2774049803705c2076c013828a8303002418f80a480a7002408e80a5023a00240008a23006e014a017c02f0012271a048cc1f012213820bfc16b0b1213a2079c0f3015a031c69f40f381e635120bec17b1a7203148c1417b803a02ec69d417585a6596a09fc13f02b505be7e592330a9e488a042cc971d9602147674161992e3b3c0568eb882773cf48d28151029e34fc9849012827335cc2a78d7e826b412481f854f1f2104c60438684806f00dc052412988aa09b201bc03714ad049e25a81dc824b15dc095407d896a01f2017c009005d03de07b919a811302244ad41239d8e3b542a78e6281bf046c60940dd81be037474a411f9d46047c74c95771d3602b40638c8d1d3e03e422e411f8146028474f8e6d1d350476004856f023a284c2e28f48823b04742b781ab066a4ffc0268009142a2834717839907260f2450882dd06aa1afc0b987d2823b00242b782d71425046e52b8133140504666c48a6519a9043e0879035209602b4674410f821e03140638cee821f339405c903a821b015c1da80b9018e1672083ce0f22720a8483e41039e7a051c80940f7a34e153c7d7409fa84a531c03680cf183d01c60f9817111620f1c6ca88fe80df00f402786a70a2a1aba01ec56f0079014e2bf8428807b040c2b7857500de11940008053084231141be86490aee013c2e693fb03ce03dc622800d1d6e07342578071007a4bdc920809f08d503de0008107113253b4627406f800215d40298c450c92013c0068465079617349fd9605257204a410180f7001a0c0c75b81cd00e201bc0e0803d08d503de2bb8182809f03dc027856f0207040c232404f8012013c07b800114b5041e000800914b5013e02781058ade0482027c0f70ade013c082846507ae040c26b846521f2123435c859b08ca538c87c842100120ccc4ee80931d6e0c0c60784af0cf2565405685f3117603e4601410581ee014e1e88464809f014c004804e80a70d7c25f81f103be) (ReplayFast.packedGroup 6 0x1edc3aa92e10de23c6c002803911923a0c1248e86815f005464b80310006019c74a80e31d9e1ab4058808f05ce3ac4760957725b2581430284cf04921cbc7688e831d1e19fc05740b1802a008c01880671d2a3b3c64b84370a7e4d5c758849d0dde1e7c07380e50bda19fc768866f097245bc33995d700ad01ae64b8ecb00aa054472540559d961d9c02a4067802a3b3c00180670d4e01ac0588259192e023c96c8eb081630934001406b80ce000c00a86a7049a094cb02938729f602d421b83fb24ed019e767800300ce01ac64b824d04a63a1c7418781007207f405980b518363b442f880b101cd02d601183768167000c1268e8704a63a0c0fe803905320bac10d87210eaa039c01d85f11d7223a4768406b84b2000a033c00304b2046a032c01504ae0592028c02301f6014202ec0230b1501560ac81571ce5004e0048013014900d6011835f136d00ce0118142802715cc003c12b1211000e00480072026000c0198013190a2f8c09d4033806a001e0018009002634fc0ac8153230a469474f842f021205e49a582e70222425c07b80d103ce51b420040038046005400480131a7e498c0018007265e1d9c79e8c8502a2469429e946d11a60faa003c0131a7e01ac80940038012004c69f844b089e000c8098153230a10bc74f4003804600548c891a9000617bc8d585f318760b642f692630026113c29e805d001a4c1c997847900621a5401988ed1e79000e00a802324c6004c227853d00ba464422591a9001a34fc02a83cf01ce1edc3aa87690de2000c06d800701da3c6c70780d701c2497c8098235285601443c98195041d000e00a91a924c6004c227853d00ba015407387550de21ee4385844b079e06148c893071a7e02d405984a3093e3c6c8d3919b00061384b3081671f5d01760118009002634fc0f9812f2026054c74f40558026113c22580091a7e00cc79e842f1d3e054c01ac767202500ce00a81850026113c29e80091a7e04dc0a68c852026067ca3692091c1e11dc06c8035271a03b2009c0150012004c019805502063a7c02e92630a7a10fc204964528da4644085801523524c1c0d085790d62138435391a701ee05fc09385ef2355017600a8009002601540818e9f0066017429d8bc480bb00cc009805502061bec74f4055802a008c004801320260154b209263014a077c13a4055802a00cc29e96408083005408496450a7a425c05e96028067004c80991a5029e05540918f3c8027005407a801324c61d9cb01807708ba3cf474f801b230e052c8d2853b006646440788404806702848d44013802a008c07a806703e64cbcaeb96432c8e061400981c503863cf47d791a722f200cc0cf933f1d3e052c8d282e3087e461c8c8839d0a4a128c06a881d0ed60ce4afd403380460054b2181c5234e591c79e80f51c1e01740198041007e01dc8c3907d088a10e412591a9234a1ad48c88c3b0a42015202ec0150046383cb238f3d00ba590c0e19179038a469c99780f52bae004c7d781a903e6061403381311876092c12791a920fa44e48928107273e019415d81b5012a1bcc8d591050cf617ec23c860516062d72098c0232c8e3cf4b2181c3064e45e2035c06b02a64614091c7271d3d02b60438b4c8107048c0a280ad03ae04c45128a590266293c096808302e601fc09c813d0aea057a09ec015004614ec22c9036827300540118a25149e01fc52c8173010607cc6ed853b080e485a099c015024604c4099827f149104ce00a814502661a9c3f081388267048c09894fd149104c60118015015a075c0a2804d03e604c409e813282bf13cc066904a8267005439d804d026653f4522413d8046005402680a5028a02b40f981310e76075c04387bb186104c60a48015009a029435281d72a662a1c0988a21149601fc5ac84128263005402680a50d4a021c6f1815b0aaa1ea41aa82e10dc65094367857d0c7a0054026813102e605ac21a813c826300540268131014904f64bc8a41056227f2056c01500460514091819913b6277c02680a503e6076405689d7029205cc09e414995b2005209ec015150e01fc81d40ad804600540cc804d014a14cc0ec873b010e4e243d387a30e12008c00a8199009a029429986a516b204f42968efb015a057a0a2c015024600040188a48824715d42b7812d002a008c05295330d7204e401889fb04320cc43d787610246008ca5281988273008c05281d903e604ce27980cd186104b600a853d002104ae0118275025204ac28289c300460054301812b0d4a09d428281db025207cc5ac8dfa8257005402686030252008c13a835f027a075c19688b4825300245024125802a022c018811d8012284208dc1611d9e325cabb808f1d61032e06582df0142061c6cf40898e06385c04485f50dba257208cd3070029040625b8c1e8047002408c8101004627da08cc0152582005408d800902320b5c05280231e9214bc08e8a15142213241c193ff1419048e5248585085104760a48014823700240118a048203046408d83cf0201046e00480231415046600a80231e9204742a14101802a06fc95f40ed81b23c6a058c7b70eaa4b84378939101623c6a011c0151e92145401140df91a60052049c02b07b20b2a040c21902662692011c015066a02041cc801501020cd49ff8f490a7a008c78083010606024cb2096030aea))) (q (ReplayFast.packedGroup 6 0x240208111003a0464b2092f90ece4bdc3768325088e10fc222807300ea030c06780d1021200ac016803b0d2e02bc122867704ba0f6416d8f1326ae12cc1ae958100e206340448c3a803b000c0179641003a00bc0019641010a022a00ec4452859000e0248031003a037c01780850232017401c804901e200bc00e808500761a5c2f183c5006208c411580df009e00941108119012e08f408481230216178c018961b2b9a0184001405d8cde06ec6264003805e02140048a11025e01449e5844704aa000c79383fd028e3fe2027c00910564ae200ec0df009203c411580310072007402e8069009e16dc07f4069809203c411580310b5a101c05a8262809f03cc001817b009e045a02ec01d005e00e42a1804901e208ac01880bf0182158c203805d000601a40be401d805e00e42a180f100920464018968f07fe447c07c83e101c248a42ba8003015a007407440f18092037c08394e30bd60b2c078880c820f012406f802f29c6096c2f540ff80ba158a078c245017e1172024c009141600e4055802f010a037c02483ff01fe2bd492980f1020e40340509018820f037c017808500920ffc07f8af501e2494c0838f3701423d0a083c02f009203fc57a80df010a051c08f40f19e7203c480740ff81be00bc042804907fe000c00e9197014603fa00ec02f010a031c00e8f432032462c0a38519023d03fe0178f392306403c28c80f1828e3a6a024c009005e02149e5888b10fe012400180a312a50126004802f010a4f2c445887f01be25f40248952815b048427980ad000502ae2bb805080bb03fc02e4053931a021c4c8403981e204cc0178325009a00e41ff8407020e014c69b4039826602ac004802f007215cc097804d09361dd4070812a815700bc01c8009026e28340268a1502660c940558c3b027604e42f98f42827715cc026813b1e7102ae99f800904f2092c12780ab055a25c209dd17501c204ac0a3900e8273283403f85f5028e54040364137801200bc01c8573025e0c9408f4133801200bc01c804d006700cc50a40f1805e00e419280f0822f460c22e8d3a81d346548cc86bb22e901860cb888f074a18ca021c0e901a2018201ac0351392010a04fc1170432021c49a40678106019a025c57f0241008e011804a802b027c00a4071804601c2026c04d002900c601880148263176c00a412b80464232093c02302e1048e011955a82370a9c00a4115804605b2030c0610029042e01183208213008c17d41078046071a081c023103903ee011817681ef008c48e40f5a2de0052076c27f0029018e011806281d3008c5cc40e7804622da072c7e10029038e011891a81c3008cabd40dda9ae005206dd4c700290366a57801481af4bf400a40d58e760052059c6af002902c63568014815f1a9c00a409b8d4a0052042c53d002901e6011892480db008c0cc406b804609d2033c0231205017e011837480bb008c184405b80460dca028c02303e5011e01189da808b008c4ea40438046277a01dc6b1002900e629d80148053008c489400d9756160c5cd40059d9e005401c8003000a3ae4006825700ba10e421f843d22c63b2c0148b54801b008c0028eb90072325c006808f00a1003600a8023192e016c0028eb90072003474a804500764bf47ce849509724cbc0e38ed11ce63aa433f84e680770054022800d1d2a325c0028eb900061ab401d84371d621274377879f01ce011c0218e86808f00540068e95192e127437586f5000a3ae49b08ec1001208ec2f8825f1da212e4478802d1cbe0ebc2838299283e1de413d866f0ce630241b782d5033901160068e95192e001475c85ed008a10dc758849d0dde1e7c07340458dfe0052002c00d1d2a0fa4022800502c101160068e950006094412b805d1d0e3a0c15c85f3068a1cac3aa80e680730054001803904a23b3c743805d0a7e535c76580451d7217cc0b585230a3e392c71e8ecc808b005401c805d29ae000c1288e8704ae3a0c0fe9361222e3b04758839f008a017c392871d0dbe03a410d847710ee0a64023405f802a00e402e94d70006094474382571d063b3c026800d28263b4447884b914c6392c1938ea90d2a1c6202ec00304a23a1c12b8e8303fa003474a8ecf267e302406e82a118823b4402a9689119217b48af8eb880ab00fc15087250dbe086a01cc015004601340068e95192e016c071806b0a7e3b3c0b0808f1d6255dc1d1940d212617b4a818ecd038e3b44754867f0379003600a8023000609640068039010a1bfc04d4039802a000c006856f04b2325c767803b0a7e023c7628eb0801b0054001824d1d0e094c7418ecf00721ba497094131da200340fe8259192e017497b86ed1c7a4be40d4802b1d9a3aa402f82c300aa12849c886ad0076045476085ed0c56525a02ec003049a3a1c12c8e4b064e3aa402b80fb00b900e6011800d0006096464b82531d0600e47678f1b07020584028ceb12126034499792f700ad00360018ecf001a09347438259192e035c0708e7300a201740338e4a800b008c7678eb9192e001474382f709123b342528e3d1da2392c9ae8067864e3aa2002cecf1d720014021c0031d9e039c2f680788077005401180310006019c74a8ecf0d5a325c0578eb902c214fc00280e7007617b42f78e871da2025c33782d922de066c03680570446010a002c0e30006) (q (ReplayFast.packedGroup 6 0x240028003013a001c0058a11140a03f479d4007800200ca001c0010006560c0454003801200040358001140a0034001800702d2029406e8001001e0b844b8400f80020324506400d800a002e0008a148007000400380030016168c009400b800202943ae808703be378c3d7876127c225c2003c001023900160008009000a0684003400581ae14bc0268009000602940ef84f1000204a2001c06b000300e400280af01aa03942bb8023001602f40688003002a10046c6857500360cdc62280a700020034098800e801b002c011800501aa034400a90930aea02bc0728c451b1a0cdc0f380030072138400680348003001405780d50016034400a80e5212615d462281e700720004270800d002200ba007c00f00ad0056001800b000a02bc05980e501aa15d462280428007002c06880bd019e15dc00280af01ca035400a805d00ee15d400c801b03ee000c034840100921b6cb3b82d2801715d4005400f804615dc00280af01ca035401c809f076a02e4630400b8042003c2bb8005015e02cc06a800901ca00e4014801503ce1454792801f004a010499f805900e2009c35185d70bb2175403d803d002e01dc05f8291005a002c4b7801d02b9002e00280d50082016499f80390016315c05080c72059009e00280690db500962bb81e7004a00acb2d8005015e02cc06a8021004e0b9c28a8f25001e00240728039005a033409a402d8aee001405780e501ed003600280af0166145479281e701ca012c006402b800a035400b802d221900960f38027000a035417380af01661454010800f004600240728039011a04440668056803f001405780b30a2a079c00780230aee039406a803900ba01041738025004e036404681112cb6005cb4b8035003e00da013c005015e03940804025800a035400780af0166145402082e703ce15dc0729503097200b460f965b011900860078577000a02bc05980e501aa00540188001023615d40f380ef0d2a1a34270807d00ba196404680411b1a0c4cb2d400f801e009400280af01ca035407c805d03ed003e00280d5015e03942ba80b3004a000408d852b0076079c2bb852f001e0fa425580210d1e18f401380f71a6242945cd852717a9009e2bb80090055003e00280d5015e03942ba80b3007603bc2bb800e804b001405780e501aa1eea011c005015e145c05940118aee0014057800901ca009a002c56f000a04b4008802500ba008a012c0f92761008e008812d00b24cfc00284070aee008c0128011025a016499f8005080e00e4022803f1faa400481a8dd500d2011a01fc011025a016499f8005080e00e400a8339018e37447e88ffd1f6600fc150868300d23f842c082b903fa03ac04c8a5318823fcc23b903311aa40f2022c039186d0096008812d000a101c01c802500d230dc02c933f007201147ea9001206a3754023cfe5057207f402a88d6808b016499f80390152028c0638dd1205240dc7e88ffd007e0a8428c868300d20b7c04a82b91fc10096008812d00b24cfc00284070aee008e012811500fe01148488e2d22aa0a84011404582e6011403140238566049a002c12d0aee004401c80c101a2447c03b845d2c064cfc1ff85eb002e15d40f3805d0282596c0fb80cb09e6027c0e480051eee051c8254011802a079c096801100c2008c3ca8e6d05ce55dc1f684070626023406885772cb5008e0088023008714540204023804604b43dd4023825a0d6c02780390222010c023810f00de008c1d6404f83ce0004270812d009e39b417395770119013e0f3800109c204b401c8043008e043c248806f20a641142a78f96808f15dc022c03101ed010e2bb8031025a003e01c80f7001d00e62bb804e80531a6428580b2804f243403340158086011400a8043005201342bb80090aea009c06b805101ea026c01c80ed094e008c0d74045805201342bb80d700a203d404d80090072010c07684a700ca4e1c029802329f5005602c87810029010e0148149001226fc0228029001201340008043014a0d5c09f4043814a021c69380471e1a2712011c519004500e606980d100b6036a011c03900de0ed200ac1e70052026c021804d0046074400a403b8aea009a017d04920a6028c8174029820a168c055812d020a004401784bf0a5e00a4036810302b500a6017803b01f201dc00d8fc924a6079c90c81050afe017c0ef81d90051017e81c9053014240ba01dc0110a2a0044017803b020a077c0ec806d005315dc014873f00f100ee03080090076003a01ac091076900be0088009020a168c02f85770a2a00d401780590bd603ea01cc10d0072015a01dc4ab094d00de01d8b2e800700dc001406580ca000a038d453000501a6128800280c302c4001405d84b2000a02cc2570005014e1248002809f15bc0284049815e02da020c44b035d00ee2c18d06807300e406380b9192500e664e80c51d7d00be0178039014602ec6aa40399a9e023c8ef402fa37a352405c91c28057020c483402580da038c19f401d8102014a001c02f004a021406f8009141a0074000802f004a000c97c92f70dda00ac06f80cf048a016404280090065009600e80df0062000c004964125ee1bb404980cf05f2158a00ec0030dda044c016802b25ee0344067876725f21c9c07a8111003a00ec05782450cee0fac1a684f901ce563200ec003005e) (ReplayFast.packedGroup 0 0x1000619ec09240038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38240 : (runProg 6 (evenMask 217) (s38240,get4 s38240 0) p38240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [57] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s38240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4108,Z7439,(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z5370 u26 26),(R Z7813 u116 116),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R Z5872 u60 60),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,Z6985,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4486,Z7535,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5571,Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6729 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7089,Z2888,Z2888⟩⟩,⟨⟨Z386,(R Z4935 u60 60),(R Z7645 u28 28),Z386⟩,⟨(R u84 Z1225 84),(R Z5679 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z6803,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z7204,Z3385,Z3385⟩⟩,⟨⟨Z650,Z5234,(R Z7740 u28 28),Z650⟩,⟨Z1614,(R (R Z5781 u42 42) u60 60),Z1614,Z1614⟩,⟨Z2403,(R Z6876 u116 116),Z2403,Z2403⟩,⟨Z3689,Z7294,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4263 u26 26),Z7456,(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R (R Z5387 u26 26) u107 107),Z7834,(R u84 Z894 84)⟩,⟨Z1829,(R u58 Z6213 58),Z1829,Z1829⟩,⟨Z2719,Z7009,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4586 u42 42),(R Z7562 u116 116),Z290⟩,⟨Z1088,(R Z5602 u50 50),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7133 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4988,Z7670,Z473⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5705 u60 60),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,⟨Z3496,Z7231,Z3496,Z3496⟩⟩,⟨⟨(R u110 Z691 110),Z5291,(R (R Z7757 u28 28) u116 116),(R u110 Z691 110)⟩,⟨(R u1 Z1672 1),(R (R Z5800 u60 60) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u107 107),Z6901,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3756,(R Z7333 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4306 u26 26) u60 60),Z7475,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z5403 u26 26) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1855,(R u58 Z6469 58),Z1855,Z1855⟩,⟨Z2827,Z7040,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R Z4644 u60 60),(R (R Z7595 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5636 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z6766,Z2033,Z2033⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7158,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5027 u60 60) u107 107),Z7699,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5741 u50 50) u60 60),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R Z2289 u107 107),(R Z6844 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3572,(R Z7254 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z736 71),(R Z5335 u26 26),Z7773,(R u71 Z736 71)⟩,⟨Z1739,Z5820,Z1739,Z1739⟩,⟨Z2489,Z6925,Z2489,Z2489⟩,⟨Z3801,(R Z7375 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4430 u42 42),(R Z7502 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5512 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1903,Z6713,Z1903,Z1903⟩,⟨Z2862,Z7062,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z339 7),(R Z4692 u50 50),(R Z7621 u116 116),(R u7 Z339 7)⟩,⟨Z1197,(R Z5661 u60 60),Z1197,Z1197⟩,⟨Z2067,Z6784,Z2067,Z2067⟩,⟨Z3333,Z7184,Z3333,Z3333⟩⟩,⟨⟨Z599,Z5050,Z7722,Z599⟩,⟨(R u27 Z1566 27),(R (R Z5762 u42 42) u50 50),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,⟨Z3619,Z7274,Z3619,Z3619⟩⟩,⟨⟨Z782,(R Z5352 u26 26),Z7791,Z782⟩,⟨Z1761,(R Z5848 u60 60),Z1761,Z1761⟩,⟨Z2596,Z6952,Z2596,Z2596⟩,⟨Z3880,Z7416,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4192 u26 26),Z7443,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5375 u26 26) u42 42),Z7820,(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R u58 Z6029 58),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2660 u116 116),(R Z6993 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,Z7541,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R Z5579 u60 60),Z1062,Z1062⟩,⟨Z1957,Z6735,Z1957,Z1957⟩,⟨(R (R Z2902 u54 54) u64 64),Z7104,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4942 u26 26) u42 42),(R Z7649 u28 28),(R u65 Z415 65)⟩,⟨Z1232,Z5686,Z1232,Z1232⟩,⟨(R Z2131 u107 107),Z6809,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3434,Z7216,Z3434,Z3434⟩⟩,⟨⟨Z654,Z5251,(R Z7744 u28 28),Z654⟩,⟨Z1637,(R Z5785 u42 42),Z1637,Z1637⟩,⟨Z2413,(R Z6881 u116 116),Z2413,Z2413⟩,⟨Z3716,Z7298,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4275 u26 26) u42 42),Z7461,(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z5391 u26 26) u50 50),Z7841,(R u84 Z902 84)⟩,⟨Z1833,(R u58 Z6305 58),Z1833,Z1833⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),Z7017,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4600 u50 50) u107 107),Z7571,Z296⟩,⟨Z1114,(R Z5616 u42 42),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),Z7140,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z486,Z4995,Z7674,Z486⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R Z5710 u42 42),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6830,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3505,Z7239,Z3505,Z3505⟩⟩,⟨⟨Z705,Z5297,(R (R Z7761 u28 28) u116 116),Z705⟩,⟨(R u65 Z1695 65),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6906,Z2463,Z2463⟩,⟨Z3761,Z7350,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4312 u26 26),Z7480,(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R (R Z5407 u26 26) u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1865 u116 116),(R u58 (R Z6545 u28 28) 58),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2833,Z7047,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z327 71),Z4656,Z7601,(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5640 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6771,Z2044,Z2044⟩,⟨Z3256,Z7162,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z548 12),Z5035,Z7707,(R u12 Z548 12)⟩,⟨Z1490,Z5749,Z1490,Z1490⟩,⟨(R (R Z2293 u76 76) u107 107),Z6848,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R Z5339 u26 26),Z7777,(R u71 Z745 71)⟩,⟨Z1744,(R Z5827 u50 50),Z1744,Z1744⟩,⟨Z2498,Z6934,Z2498,Z2498⟩,⟨Z3809,(R Z7386 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4452,Z7507,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z5521,Z1025,Z1025⟩,⟨Z1911,Z6717,Z1911,Z1911⟩,⟨Z2866,(R Z7072 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z343 7),(R Z4704 u60 60),(R Z7628 u116 116),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R Z5665 u42 42),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2072,Z6788,Z2072,Z2072⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩,⟨⟨Z623,(R Z5054 u60 60),Z7727,Z623⟩,⟨Z1583,(R (R Z5766 u42 42) u60 60),Z1583,Z1583⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6864,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3642,Z7278,Z3642,Z3642⟩⟩,⟨⟨Z798,(R Z5356 u26 26),Z7795,Z798⟩,⟨Z1765,(R Z5852 u60 60),Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z6958,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3884,Z7420,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4216 u42 42),(R Z7447 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5379 u26 26) u42 42),Z7824,(R u65 Z854 65)⟩,⟨Z1821,(R u58 Z6077 58),Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R Z6997 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z265,(R Z4548 u60 60),(R Z7550 u116 116),Z265⟩,⟨Z1072,(R Z5586 u60 60),Z1072,Z1072⟩,⟨(R u110 Z1968 110),Z6740,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7118 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4950 u26 26) u60 60),Z7654,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5692,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2169 110),Z6813,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3447,Z7220,Z3447,Z3447⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5265,(R Z7749 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5790 u50 50) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2437,Z6889,Z2437,Z2437⟩,⟨Z3733,Z7302,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4280 u26 26) u107 107),(R Z7466 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R (R Z5395 u26 26) u60 60),Z7845,(R u84 Z906 84)⟩,⟨Z1837,(R u58 Z6329 58),Z1837,Z1837⟩,⟨Z2764,Z7023,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4616 u60 60) u107 107),Z7579,(R u7 Z305 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5626 u50 50),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7147,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),Z5001,Z7682,(R Z490 u76 76)⟩,⟨Z1433,(R (R Z5719 u50 50) u107 107),Z1433,Z1433⟩,⟨Z2247,Z6834,Z2247,Z2247⟩,⟨Z3521,(R Z7246 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5308 u60 60),(R Z7765 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5811 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6912,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3784,(R Z7358 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4392,(R Z7484 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5412 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1870 u116 116),(R u58 Z6597 58),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2853,(R Z7051 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z331 71),(R Z4668 u60 60),Z7606,(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5646,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z6775,Z2053,Z2053⟩,⟨(R (R Z3260 u125 125) u128 128),Z7166,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5040 u60 60),Z7713,(R u12 Z555 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5753 u42 42) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6852,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3608,Z7264,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z751 71),(R Z5344 u26 26),Z7781,(R u71 Z751 71)⟩,⟨Z1752,Z5836,Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3827,Z7404,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4464 u60 60),Z7513,(R u84 Z179 84)⟩,⟨Z1038,Z5531,Z1038,Z1038⟩,⟨Z1921,(R Z6721 u28 28),Z1921,Z1921⟩,⟨Z2873,Z7076,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z363 71),Z4720,(R Z7633 u28 28),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R (R Z5670 u42 42) u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2076,Z6792,Z2076,Z2076⟩,⟨Z3359,Z7195,Z3359,Z3359⟩⟩,⟨⟨Z635,(R (R Z5198 u26 26) u42 42),Z7731,Z635⟩,⟨Z1595,(R Z5773 u42 42),Z1595,Z1595⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6868,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3649,Z7282,Z3649,Z3649⟩⟩,⟨⟨(R Z806 u76 76),(R Z5360 u26 26),Z7800,(R Z806 u76 76)⟩,⟨Z1787,(R (R Z5860 u50 50) u60 60),Z1787,Z1787⟩,⟨Z2620,Z6973,Z2620,Z2620⟩,⟨(R Z3967 u60 60),Z7426,(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u60 60),(R (R Z7451 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5383 u26 26) u107 107),Z7829,(R (R Z885 u20 20) u26 26)⟩,⟨Z1825,(R u58 Z6181 58),Z1825,Z1825⟩,⟨(R (R Z2689 u20 20) u50 50),Z7003,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z270,(R Z4570 u42 42),(R Z7555 u116 116),Z270⟩,⟨Z1076,Z5591,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z7129 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4979,Z7660,(R u65 Z431 65)⟩,⟨Z1317,Z5701,Z1317,Z1317⟩,⟨Z2177,Z6818,Z2177,Z2177⟩,⟨Z3469,(R Z7225 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z683,(R (R Z5279 u50 50) u107 107),(R Z7753 u28 28),Z683⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5795 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2449 u107 107),Z6894,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3739,Z7314,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4292 u26 26) u50 50),Z7471,(R u1 Z38 1)⟩,⟨Z915,(R Z5399 u26 26),Z7850,Z915⟩,⟨Z1848,(R u58 Z6377 58),Z1848,Z1848⟩,⟨(R (R Z2770 u118 118) u125 125),Z7031,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4632,(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5631,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,Z7153,Z3211,Z3211⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z5011,(R Z7692 u28 28),(R u27 (R u12 Z496 12) 27)⟩,⟨Z1447,(R Z5730 u60 60),Z1447,Z1447⟩,⟨Z2279,(R Z6840 u28 28),Z2279,Z2279⟩,⟨Z3545,(R Z7250 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z5328 u26 26),Z7769,(R u7 Z722 7)⟩,⟨Z1713,(R Z5815 u107 107),Z1713,Z1713⟩,⟨(R u110 Z2482 110),Z6920,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3794,Z7364,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4408,Z7492,(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5416 u26 26),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R u58 Z6673 58),Z1893,Z1893⟩,⟨Z2857,(R Z7058 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),(R Z4682 u50 50),(R Z7616 u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5653 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2059,Z6780,Z2059,Z2059⟩,⟨Z3319,Z7176,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5045 u50 50) u60 60),Z7718,(R u12 Z564 12)⟩,⟨Z1557,(R (R Z5758 u42 42) u107 107),Z1557,Z1557⟩,⟨(R u110 Z2323 110),Z6856,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3615,Z7269,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z771 12),(R Z5348 u26 26),(R Z7785 u116 116),(R u12 Z771 12)⟩,⟨Z1757,(R Z5842 u50 50),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6943,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z7412,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R Z4474 u42 42),(R Z7520 u116 116),Z194⟩,⟨Z1047,(R Z5550 u42 42),Z1047,Z1047⟩,⟨Z1925,Z6725,Z1925,Z1925⟩,⟨Z2877,(R Z7080 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z367 71),(R Z4732 u60 60),Z7639,(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),(R (R Z5674 u50 50) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2080,Z6797,Z2080,Z2080⟩,⟨Z3376,Z7199,Z3376,Z3376⟩⟩,⟨⟨Z644,(R Z5203 u26 26),(R Z7736 u28 28),Z644⟩,⟨Z1603,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1603,Z1603⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6872 u116 116),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3670,Z7287,Z3670,Z3670⟩⟩,⟨⟨(R Z810 u76 76),(R Z5366 u26 26),Z7808,(R Z810 u76 76)⟩,⟨Z1792,(R Z5866 u60 60),Z1792,Z1792⟩,⟨(R (R Z2635 u49 49) u59 59),Z6979,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨(R Z4088 u107 107),(R Z7434 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u60 60),Z7440,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z5371 u26 26) u60 60),(R Z7815 u116 116),(R u65 Z840 65)⟩,⟨Z1814,(R u58 Z5977 58),Z1814,Z1814⟩,⟨Z2657,Z6986,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,Z7536,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R (R Z5575 u50 50) u60 60),Z1056,Z1056⟩,⟨Z1951,Z6731,Z1951,Z1951⟩,⟨Z2897,Z7090,Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4939 u26 26),(R Z7646 u28 28),Z387⟩,⟨(R u84 Z1226 84),Z5680,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),Z6806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z7209,Z3386,Z3386⟩⟩,⟨⟨Z651,Z5240,(R Z7741 u28 28),Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5782 u42 42),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6878,Z2404,Z2404⟩,⟨Z3690,Z7295,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4264 u26 26),Z7457,(R u65 Z27 65)⟩,⟨Z897,(R (R (R Z5388 u26 26) u60 60) u107 107),(R Z7835 u116 116),Z897⟩,⟨Z1830,(R u58 Z6217 58),Z1830,Z1830⟩,⟨Z2735,Z7010,Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4592 u107 107),Z7567,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5606 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6749,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7135 u28 28) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z476,(R Z4989 u60 60),(R Z7671 u116 116),Z476⟩,⟨(R (R Z1339 u94 94) u122 122),Z5706,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2198,Z6824,Z2198,Z2198⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩,⟨⟨(R u110 Z693 110),(R Z5292 u50 50),(R Z7758 u28 28),(R u110 Z693 110)⟩,⟨(R u65 Z1689 65),(R Z5801 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6902,Z2454,Z2454⟩,⟨Z3758,Z7337,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4307 u26 26) u60 60),Z7476,(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5404 u26 26) u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,(R u58 Z6497 58),Z1857,Z1857⟩,⟨Z2830,(R Z7043 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z324 71),Z4648,(R Z7596 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5637,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,Z6767,Z2036,Z2036⟩,⟨(R (R Z3235 u61 61) u64 64),Z7159,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5028 u107 107),Z7701,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1484,(R Z5742 u50 50),Z1484,Z1484⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6845 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3574,(R (R Z7255 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z739 71),(R Z5336 u26 26),(R Z7774 u116 116),(R u71 Z739 71)⟩,⟨Z1740,(R Z5821 u60 60),Z1740,Z1740⟩,⟨(R u110 Z2491 110),Z6926,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3803,Z7377,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4434 u107 107),Z7503,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5515 u50 50),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1905,Z6714,Z1905,Z1905⟩,⟨Z2863,(R Z7066 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),Z4696,Z7622,(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z5662,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2068,Z6785,Z2068,Z2068⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨Z609,Z5051,Z7723,Z609⟩,⟨Z1577,(R Z5763 u42 42),Z1577,Z1577⟩,⟨Z2336,(R Z6861 u116 116),Z2336,Z2336⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩,⟨⟨Z787,(R (R Z5353 u26 26) u42 42),(R Z7792 u116 116),Z787⟩,⟨Z1762,Z5849,Z1762,Z1762⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6953,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3881,Z7417,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4200,(R Z7444 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5376 u26 26) u42 42) u50 50),(R Z7821 u116 116),(R u65 Z849 65)⟩,⟨Z1818,(R u58 Z6041 58),Z1818,Z1818⟩,⟨(R Z2661 u116 116),(R Z6994 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,(R Z4532 u50 50),(R Z7544 u116 116),Z247⟩,⟨Z1064,Z5580,Z1064,Z1064⟩,⟨(R u110 Z1961 110),Z6736,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2914,Z7107,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R Z4944 u26 26),(R (R Z7650 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5687 u50 50),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2163 110),Z6810,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z5256 u60 60),(R (R Z7746 u28 28) u116 116),Z657⟩,⟨Z1638,(R (R Z5786 u42 42) u60 60),Z1638,Z1638⟩,⟨Z2415,(R Z6883 u116 116),Z2415,Z2415⟩,⟨Z3718,Z7299,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4276 u26 26) u42 42),Z7462,(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z5392 u26 26),(R Z7842 u116 116),(R u84 Z903 84)⟩,⟨Z1834,(R u58 (R Z6309 u28 28) 58),Z1834,Z1834⟩,⟨Z2757,Z7019,Z2757,Z2757⟩⟩,⟨⟨Z297,(R Z4602 u107 107),Z7572,Z297⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5617 u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z6754 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7141,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4996 u50 50),Z7675,(R Z487 u76 76)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R Z5715 u42 42) u60 60),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R (R Z2213 u41 41) u59 59),Z6831,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3506,Z7241,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5301 u50 50) u60 60),(R Z7762 u28 28),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5806 u50 50) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z6907 u28 28),Z2472,Z2472⟩,⟨Z3762,(R Z7355 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4372,(R Z7481 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5409 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),(R u58 (R Z6549 u28 28) 58),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2836,Z7048,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),Z4664,Z7602,(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5641 u50 50) u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z6772,Z2047,Z2047⟩,⟨Z3257,Z7163,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z550 12),(R Z5036 u50 50),Z7709,(R u12 Z550 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5750 u60 60),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2294 u76 76),Z6849,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3593,Z7261,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),(R Z5340 u26 26),Z7778,(R u71 Z746 71)⟩,⟨Z1746,Z5831,Z1746,Z1746⟩,⟨(R Z2505 u128 128),(R Z6936 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3823,(R Z7390 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4456,Z7508,Z141⟩,⟨Z1028,(R Z5526 u50 50),Z1028,Z1028⟩,⟨Z1914,Z6718,Z1914,Z1914⟩,⟨Z2868,Z7073,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z344 7),Z4708,Z7629,(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R (R Z5666 u42 42) u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2073,Z6789,Z2073,Z2073⟩,⟨Z3352,(R Z7192 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z5056 u60 60),(R Z7728 u116 116),Z625⟩,⟨Z1588,(R Z5767 u42 42),Z1588,Z1588⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6865,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3644,Z7279,Z3644,Z3644⟩⟩,⟨⟨Z800,(R (R Z5357 u26 26) u50 50),(R Z7796 u116 116),Z800⟩,⟨Z1766,(R (R Z5855 u50 50) u60 60),Z1766,Z1766⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6962,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3885,(R Z7421 u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R Z7448 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5380 u26 26) u42 42) u60 60),(R Z7825 u116 116),(R u65 Z856 65)⟩,⟨Z1822,(R u58 Z6081 58),Z1822,Z1822⟩,⟨Z2665,(R Z6998 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z267,(R (R Z4554 u42 42) u107 107),Z7552,Z267⟩,⟨Z1073,(R Z5588 u42 42),Z1073,Z1073⟩,⟨(R Z1973 u118 118),Z6741,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7122,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4966,Z7656,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5696 u50 50) u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6814,Z2171,Z2171⟩,⟨Z3449,Z7221,Z3449,Z3449⟩⟩,⟨⟨Z679,(R Z5266 u60 60),(R Z7750 u28 28),Z679⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5791 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2441,(R Z6891 u28 28),Z2441,Z2441⟩,⟨Z3735,Z7303,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4283 u26 26),Z7468,Z35⟩,⟨Z908,(R Z5396 u26 26),(R Z7846 u116 116),Z908⟩,⟨Z1838,(R u58 Z6333 58),Z1838,Z1838⟩,⟨(R (R Z2766 u118 118) u125 125),Z7024,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4620 u107 107),Z7582,(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5627,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z6758,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7148,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z491,Z5005,(R Z7688 u28 28),Z491⟩,⟨(R u84 Z1435 84),(R Z5720 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u12 Z2249 12),Z6835,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3522,Z7247,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R Z5310 u60 60),(R (R Z7766 u28 28) u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R Z5812 u60 60) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2479 u64 64),Z6913,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3787,(R Z7359 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4396,(R Z7486 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R (R Z5413 u26 26) u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R u58 Z6641 58),Z1871,Z1871⟩,⟨Z2854,Z7053,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z332 71),Z4672,Z7609,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5648 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,Z6776,Z2055,Z2055⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7168 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z5041,Z7715,(R u12 Z557 12)⟩,⟨(R Z1499 u125 125),(R (R Z5754 u42 42) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6853,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3610,Z7265,Z3610,Z3610⟩⟩,⟨⟨Z754,(R Z5345 u26 26),Z7782,Z754⟩,⟨Z1753,(R Z5837 u60 60),Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6940,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3829,Z7405,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4466,Z7515,(R u84 Z183 84)⟩,⟨Z1041,(R Z5540 u60 60),Z1041,Z1041⟩,⟨Z1922,Z6722,Z1922,Z1922⟩,⟨Z2874,Z7077,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z364 71),(R Z4724 u60 60),Z7634,(R u71 Z364 71)⟩,⟨Z1217,(R Z5671 u42 42),Z1217,Z1217⟩,⟨Z2077,Z6793,Z2077,Z2077⟩,⟨Z3372,Z7196,Z3372,Z3372⟩⟩,⟨⟨Z637,(R Z5200 u26 26),(R Z7733 u28 28),Z637⟩,⟨(R Z1600 u91 91),(R (R Z5774 u42 42) u50 50),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6869,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3663,Z7283,Z3663,Z3663⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5361 u26 26) u60 60),(R Z7801 u116 116),(R Z807 u76 76)⟩,⟨Z1788,(R Z5861 u50 50),Z1788,Z1788⟩,⟨Z2623,Z6975,Z2623,Z2623⟩,⟨Z4056,Z7427,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u60 60),(R Z7452 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R (R Z5384 u26 26) u50 50) u107 107),(R Z7830 u116 116),(R (R Z887 u20 20) u50 50)⟩,⟨Z1826,(R u58 (R Z6193 u28 28) 58),Z1826,Z1826⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),Z7005,(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩⟩,⟨⟨Z271,(R Z4578 u42 42),Z7556,Z271⟩,⟨Z1077,(R Z5592 u50 50),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4982 u107 107),Z7661,Z436⟩,⟨Z1322,Z5702,Z1322,Z1322⟩,⟨(R u110 Z2180 110),Z6820,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3470,Z7227,Z3470,Z3470⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z5283 u60 60) u107 107),(R Z7754 u28 28),(R u110 Z685 110)⟩,⟨Z1659,(R (R Z5796 u50 50) u107 107),Z1659,Z1659⟩,⟨(R Z2450 u107 107),Z6895,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3752,Z7321,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4294 u26 26),(R Z7472 u116 116),(R u1 Z39 1)⟩,⟨Z917,(R Z5400 u26 26),(R Z7851 u116 116),Z917⟩,⟨Z1849,(R u58 (R Z6409 u28 28) 58),Z1849,Z1849⟩,⟨(R Z2771 u125 125),(R Z7032 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4636,(R Z7591 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5632 u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6762 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7154,Z3231,Z3231⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R (R Z5019 u42 42) u60 60),(R Z7693 u28 28),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1461,Z5731,Z1461,Z1461⟩,⟨Z2280,(R Z6841 u28 28),Z2280,Z2280⟩,⟨Z3546,(R Z7251 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z5332 u26 26),Z7770,(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),(R (R Z5816 u60 60) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u110 Z2484 110),(R Z6922 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3795,Z7367,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u60 60),Z7494,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5417 u26 26) u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,(R u58 Z6685 58),Z1894,Z1894⟩,⟨Z2858,Z7059,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4686 u50 50) u60 60),Z7618,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5654 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z6781,Z2061,Z2061⟩,⟨Z3321,(R Z7178 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5047,Z7719,(R (R u12 Z569 12) u28 28)⟩,⟨(R u27 Z1558 27),(R (R (R Z5759 u42 42) u60 60) u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u110 Z2325 110),Z6857,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3616,(R Z7270 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z774,(R Z5349 u26 26),Z7787,Z774⟩,⟨Z1758,Z5843,Z1758,Z1758⟩,⟨(R u121 Z2550 121),(R Z6944 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3866,(R Z7413 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4478 u107 107),(R Z7525 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5558 u107 107),Z1049,Z1049⟩,⟨Z1928,Z6726,Z1928,Z1928⟩,⟨Z2878,Z7083,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),Z4924,Z7640,(R u71 Z368 71)⟩,⟨Z1222,(R Z5675 u107 107),Z1222,Z1222⟩,⟨Z2081,Z6799,Z2081,Z2081⟩,⟨Z3378,(R Z7200 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z646,(R (R Z5206 u26 26) u60 60),(R Z7737 u28 28),Z646⟩,⟨(R Z1604 u91 91),(R (R Z5778 u42 42) u50 50),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u110 Z2396 110),Z6873,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3671,(R Z7288 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z811,(R (R Z5367 u26 26) u50 50),Z7809,Z811⟩,⟨Z1794,(R Z5868 u60 60),Z1794,Z1794⟩,⟨Z2651,(R Z6980 u116 116),Z2651,Z2651⟩,⟨Z4094,Z7435,Z4094,Z4094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4116 u60 60),Z7441,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5373 u26 26) u42 42) u107 107),Z7818,(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R u58 Z6001 58),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z6988,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u60 60),(R Z7537 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R Z5576 u50 50),Z1058,Z1058⟩,⟨(R u110 Z1952 110),Z6732,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7101,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4940 u26 26),(R Z7647 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5682,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z7211,Z3388,Z3388⟩⟩,⟨⟨Z652,(R Z5245 u60 60),(R Z7742 u28 28),Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5783 u42 42),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2407,(R Z6879 u116 116),Z2407,Z2407⟩,⟨Z3691,Z7296,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4266 u26 26),Z7458,(R u65 Z28 65)⟩,⟨Z899,(R (R Z5389 u26 26) u107 107),Z7836,Z899⟩,⟨Z1831,(R u58 Z6221 58),Z1831,Z1831⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7011,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4594 u107 107),(R Z7568 u28 28),Z294⟩,⟨Z1103,(R Z5609 u42 42),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),(R Z7136 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z483,Z4990,Z7672,Z483⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5707 u60 60),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2207,Z6825,Z2207,Z2207⟩,⟨Z3500,Z7235,Z3500,Z3500⟩⟩,⟨⟨(R u110 Z696 110),Z5295,(R Z7759 u28 28),(R u110 Z696 110)⟩,⟨(R u65 Z1692 65),(R (R Z5803 u50 50) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6903,Z2459,Z2459⟩,⟨Z3759,Z7344,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4308 u26 26) u60 60),(R Z7477 u116 116),(R u1 Z45 1)⟩,⟨(R Z969 u91 91),(R (R Z5405 u26 26) u50 50),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1859,(R u58 Z6509 58),Z1859,Z1859⟩,⟨Z2831,Z7044,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z325 71),(R Z4652 u50 50),Z7598,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5638 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z6768,Z2041,Z2041⟩,⟨Z3254,Z7160,Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5029,Z7705,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1485,Z5744,Z1485,Z1485⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6846 u28 28) u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3575,(R Z7256 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),(R Z5337 u26 26),Z7775,(R u71 Z740 71)⟩,⟨Z1741,Z5822,Z1741,Z1741⟩,⟨(R u110 Z2493 110),(R Z6930 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3805,Z7383,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4446 u50 50),Z7505,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5516,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1908,Z6715,Z1908,Z1908⟩,⟨Z2864,Z7069,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z341 7),Z4700,Z7624,(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R Z5663 u42 42) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2069,Z6786,Z2069,Z2069⟩,⟨Z3337,Z7189,Z3337,Z3337⟩⟩,⟨⟨Z620,(R Z5052 u60 60),Z7724,Z620⟩,⟨Z1581,(R Z5764 u42 42),Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z6862,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3633,(R Z7276 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z788,(R (R Z5354 u26 26) u107 107),Z7793,Z788⟩,⟨Z1763,(R Z5850 u60 60),Z1763,Z1763⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6955,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3882,Z7418,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4204,(R Z7445 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5377 u26 26) u42 42),Z7822,(R u65 Z851 65)⟩,⟨Z1819,(R u58 Z6057 58),Z1819,Z1819⟩,⟨(R Z2662 u116 116),(R Z6995 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z261,Z4536,Z7546,Z261⟩,⟨Z1067,(R Z5582 u60 60),Z1067,Z1067⟩,⟨Z1963,(R Z6738 u28 28),Z1963,Z1963⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7112,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4945 u26 26),(R Z7651 u28 28),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5690,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z6811,Z2164,Z2164⟩,⟨Z3445,Z7218,Z3445,Z3445⟩⟩,⟨⟨Z663,Z5261,(R Z7747 u28 28),Z663⟩,⟨Z1640,(R Z5787 u42 42),Z1640,Z1640⟩,⟨Z2427,Z6884,Z2427,Z2427⟩,⟨Z3719,Z7300,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4278 u26 26) u107 107),Z7463,(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z5393 u26 26),Z7843,(R u84 Z904 84)⟩,⟨Z1835,(R u58 Z6313 58),Z1835,Z1835⟩,⟨Z2758,(R Z7020 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z298,(R Z4608 u107 107),Z7575,Z298⟩,⟨(R Z1125 u118 118),(R (R Z5623 u60 60) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),Z6755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3107,Z7145,Z3107,Z3107⟩⟩,⟨⟨(R Z488 u76 76),Z4999,(R Z7676 u116 116),(R Z488 u76 76)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R Z5716 u42 42),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R Z2214 u59 59),Z6832,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3517,Z7242,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z5304,(R Z7763 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5807 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6909,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3763,(R Z7356 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4384 u42 42),Z7482,(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R (R Z5410 u26 26) u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1868 u116 116),(R u58 (R Z6565 u28 28) 58),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2850,Z7049,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z329 71),(R Z4665 u60 60),(R Z7603 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5642 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2051,Z6773,Z2051,Z2051⟩,⟨(R (R Z3258 u125 125) u128 128),Z7164,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z5037,(R Z7710 u116 116),(R u12 Z551 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5751,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2295,Z6850,Z2295,Z2295⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5342 u26 26) u42 42),Z7779,(R u71 Z748 71)⟩,⟨Z1749,Z5834,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6937,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3824,(R Z7393 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4458,(R Z7510 u116 116),(R u12 Z152 12)⟩,⟨Z1032,Z5529,Z1032,Z1032⟩,⟨Z1919,Z6719,Z1919,Z1919⟩,⟨Z2869,Z7074,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),Z4712,(R Z7630 u116 116),(R u71 Z361 71)⟩,⟨Z1212,(R Z5667 u42 42),Z1212,Z1212⟩,⟨Z2074,Z6790,Z2074,Z2074⟩,⟨Z3353,Z7193,Z3353,Z3353⟩⟩,⟨⟨Z628,(R Z5196 u26 26),Z7729,Z628⟩,⟨Z1589,(R (R Z5768 u42 42) u50 50),Z1589,Z1589⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6866,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3645,Z7280,Z3645,Z3645⟩⟩,⟨⟨Z804,(R Z5358 u26 26),Z7798,Z804⟩,⟨Z1768,(R (R Z5858 u50 50) u60 60),Z1768,Z1768⟩,⟨Z2613,Z6965,Z2613,Z2613⟩,⟨Z3886,Z7423,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R Z7449 u28 28),(R u65 Z20 65)⟩,⟨Z859,(R (R Z5381 u26 26) u42 42),Z7827,Z859⟩,⟨Z1823,(R u58 Z6089 58),Z1823,Z1823⟩,⟨Z2672,(R (R Z6999 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z268,(R (R Z4556 u42 42) u107 107),Z7553,Z268⟩,⟨Z1074,(R Z5589 u107 107),Z1074,Z1074⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7123,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4977 u60 60),(R Z7658 u116 116),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),Z5698,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2173 110),Z6815,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩,⟨⟨Z680,(R (R Z5271 u42 42) u50 50),(R Z7751 u28 28),Z680⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5793 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2443,Z6892,Z2443,Z2443⟩,⟨Z3737,Z7304,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4286 u26 26),Z7469,(R u1 Z36 1)⟩,⟨Z909,(R (R Z5397 u26 26) u50 50),Z7847,Z909⟩,⟨Z1845,(R u58 Z6337 58),Z1845,Z1845⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7025 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4624,Z7585,(R u7 Z315 7)⟩,⟨Z1129,Z5629,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7150 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z492 u76 76),Z5009,(R Z7690 u28 28),(R Z492 u76 76)⟩,⟨(R u84 Z1438 84),(R (R Z5723 u60 60) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u12 Z2251 12),Z6836,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3524,(R Z7248 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z5312 u60 60),(R Z7767 u28 28),(R u7 Z719 7)⟩,⟨Z1706,(R Z5813 u107 107),Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),Z6917,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3789,(R (R Z7360 u28 28) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4400 u50 50),Z7487,(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z5414 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R u58 Z6653 58),Z1879,Z1879⟩,⟨Z2855,Z7055,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z333 71),(R Z4676 u50 50),Z7612,(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5650 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2056,(R Z6777 u116 116),Z2056,Z2056⟩,⟨(R Z3263 u125 125),(R Z7170 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5042 u50 50),(R Z7716 u116 116),(R u12 Z559 12)⟩,⟨Z1553,(R (R (R Z5755 u42 42) u50 50) u107 107),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6854 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,Z7266,Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z5346 u26 26) u50 50),Z7783,Z758⟩,⟨Z1754,(R Z5839 u50 50),Z1754,Z1754⟩,⟨(R u121 Z2544 121),Z6941,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3830,Z7406,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4468,Z7516,(R u84 Z186 84)⟩,⟨Z1044,(R (R Z5545 u42 42) u50 50),Z1044,Z1044⟩,⟨Z1923,Z6723,Z1923,Z1923⟩,⟨Z2875,Z7078,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z365 71),Z4728,Z7636,(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5672 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2078,Z6794,Z2078,Z2078⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩,⟨⟨Z638,(R Z5201 u26 26),(R Z7734 u28 28),Z638⟩,⟨(R Z1601 u91 91),(R (R Z5775 u42 42) u50 50),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6870,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3666,Z7284,Z3666,Z3666⟩⟩,⟨⟨Z808,(R Z5362 u26 26),Z7803,Z808⟩,⟨Z1790,(R (R Z5862 u50 50) u60 60),Z1790,Z1790⟩,⟨Z2632,Z6976,Z2632,Z2632⟩,⟨(R Z4059 u26 26),Z7428,(R Z4059 u26 26),(R Z4059 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4252,Z7453,(R u65 Z24 65)⟩,⟨(R u84 Z891 84),(R (R Z5385 u26 26) u107 107),Z7831,(R u84 Z891 84)⟩,⟨Z1827,(R u58 Z6205 58),Z1827,Z1827⟩,⟨(R (R Z2691 u20 20) u60 60),Z7006,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨Z287,(R (R Z4582 u42 42) u60 60),(R Z7559 u116 116),Z287⟩,⟨Z1079,(R Z5596 u60 60),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6746 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7131 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4985 u50 50),(R Z7665 u116 116),Z440⟩,⟨Z1328,(R Z5703 u60 60),Z1328,Z1328⟩,⟨(R Z2186 u122 122),Z6821,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3489,(R Z7228 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u110 Z687 110),(R Z5284 u107 107),(R Z7755 u28 28),(R u110 Z687 110)⟩,⟨(R u1 Z1663 1),(R Z5797 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,Z6896,Z2451,Z2451⟩,⟨Z3753,Z7323,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4298 u26 26),Z7473,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z5401 u26 26) u60 60),(R Z7852 u116 116),(R Z940 u20 20)⟩,⟨Z1851,(R u58 Z6425 58),Z1851,Z1851⟩,⟨Z2825,Z7037,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4640,(R Z7593 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5633,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,Z6763,Z2024,Z2024⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7155,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z5021 u107 107),(R Z7696 u28 28),(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z5736 u60 60),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2282,(R Z6842 u28 28),Z2282,Z2282⟩,⟨Z3547,(R Z7252 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z5333 u26 26),Z7771,(R u7 Z725 7)⟩,⟨(R Z1735 u50 50),(R Z5817 u50 50),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2485,Z6923,Z2485,Z2485⟩,⟨Z3799,(R Z7368 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4420,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5509,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1897,(R u58 Z6689 58),Z1897,Z1897⟩,⟨Z2859,Z7060,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4688 u50 50) u60 60),Z7619,(R u7 Z337 7)⟩,⟨Z1182,Z5655,Z1182,Z1182⟩,⟨Z2062,Z6782,Z2062,Z2062⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5048,Z7720,(R (R u12 Z570 12) u28 28)⟩,⟨(R u27 Z1559 27),(R (R Z5760 u42 42) u107 107),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u110 Z2330 110),Z6858,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3617,Z7272,Z3617,Z3617⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5350 u26 26) u60 60),Z7788,(R u12 Z775 12)⟩,⟨Z1759,Z5844,Z1759,Z1759⟩,⟨(R u121 Z2551 121),(R Z6949 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3868,Z7414,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4482,(R Z7526 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5566 u50 50),Z1051,Z1051⟩,⟨Z1931,Z6727,Z1931,Z1931⟩,⟨Z2884,Z7084,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z369 71),Z4930,(R Z7641 u116 116),(R u71 Z369 71)⟩,⟨Z1223,(R Z5677 u107 107),Z1223,Z1223⟩,⟨Z2082,Z6800,Z2082,Z2082⟩,⟨Z3382,Z7201,Z3382,Z3382⟩⟩,⟨⟨Z647,Z5222,(R Z7738 u28 28),Z647⟩,⟨(R Z1605 u91 91),(R Z5779 u42 42),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨Z3672,(R Z7290 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z814 1),(R Z5368 u26 26),(R Z7810 u116 116),(R u1 Z814 1)⟩,⟨Z1797,(R Z5869 u60 60),Z1797,Z1797⟩,⟨Z2652,(R Z6982 u28 28),Z2652,Z2652⟩,⟨(R Z4100 u50 50),Z7437,(R Z4100 u50 50),(R Z4100 u50 50)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4120,(R Z7442 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5374 u26 26) u42 42),Z7819,(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),(R u58 Z6005 58),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,(R Z6990 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4510,Z7539,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z5578,Z1060,Z1060⟩,⟨(R u110 Z1955 110),Z6733,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7102,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4941 u26 26),(R Z7648 u28 28),(R u1 Z398 1)⟩,⟨Z1228,(R Z5685 u60 60),Z1228,Z1228⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z7215,Z3390,Z3390⟩⟩,⟨⟨Z653,Z5246,(R Z7743 u28 28),Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5784 u42 42) u60 60),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2412,Z6880,Z2412,Z2412⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4274 u26 26) u42 42),(R Z7459 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z5390 u26 26),Z7837,(R u84 Z901 84)⟩,⟨Z1832,(R (R u58 Z6225 58) u116 116),Z1832,Z1832⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7014 u116 116),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4596 u107 107),Z7569,Z295⟩,⟨Z1105,(R (R Z5615 u42 42) u60 60),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6752,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7139,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,Z4994,Z7673,Z485⟩,⟨(R u27 Z1358 27),(R Z5709 u42 42),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6826,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3501,(R Z7238 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),(R Z5296 u60 60),(R Z7760 u28 28),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5804 u50 50) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6905,Z2461,Z2461⟩,⟨Z3760,Z7347,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4310 u26 26),Z7478,(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1862,(R u58 (R Z6533 u28 28) 58),Z1862,Z1862⟩,⟨Z2832,Z7046,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z326 71),Z4654,Z7599,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5639 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,Z6770,Z2042,Z2042⟩,⟨Z3255,(R Z7161 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z547 12),(R Z5034 u60 60),Z7706,(R u12 Z547 12)⟩,⟨Z1487,(R Z5748 u60 60),Z1487,Z1487⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6847 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3589,Z7258,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5338 u26 26) u60 60),Z7776,(R u71 Z742 71)⟩,⟨Z1743,(R (R Z5826 u50 50) u60 60),Z1743,Z1743⟩,⟨(R u110 Z2495 110),Z6933,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3806,Z7384,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4450,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5519 u60 60),Z1023,Z1023⟩,⟨Z1909,Z6716,Z1909,Z1909⟩,⟨Z2865,Z7070,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z342 7),(R Z4702 u60 60),Z7627,(R u7 Z342 7)⟩,⟨Z1206,(R Z5664 u42 42),Z1206,Z1206⟩,⟨Z2070,Z6787,Z2070,Z2070⟩,⟨Z3341,Z7190,Z3341,Z3341⟩⟩,⟨⟨Z621,Z5053,(R Z7725 u116 116),Z621⟩,⟨Z1582,(R Z5765 u42 42),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6863,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3635,Z7277,Z3635,Z3635⟩⟩,⟨⟨Z794,(R Z5355 u26 26),(R Z7794 u116 116),Z794⟩,⟨Z1764,Z5851,Z1764,Z1764⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6957 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3883,Z7419,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4214 u42 42),(R Z7446 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z5378 u26 26) u42 42),Z7823,(R u65 Z853 65)⟩,⟨Z1820,(R u58 Z6073 58),Z1820,Z1820⟩,⟨(R Z2663 u116 116),(R Z6996 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z262,(R Z4546 u60 60),Z7547,Z262⟩,⟨Z1070,(R Z5584 u60 60),Z1070,Z1070⟩,⟨(R u110 Z1965 110),Z6739,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7113,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4948 u26 26),Z7653,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5691 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z6812,Z2166,Z2166⟩,⟨Z3446,Z7219,Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5262 u50 50),(R Z7748 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,(R (R Z5788 u42 42) u60 60),Z1649,Z1649⟩,⟨Z2435,Z6888,Z2435,Z2435⟩,⟨Z3722,Z7301,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4279 u26 26) u107 107),Z7465,(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z5394 u26 26),(R Z7844 u116 116),(R u84 Z905 84)⟩,⟨Z1836,(R u58 Z6325 58),Z1836,Z1836⟩,⟨Z2761,Z7022,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4614 u60 60) u107 107),Z7577,(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5624 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z6756,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7146,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5000 u60 60),Z7677,(R Z489 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5718 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨Z3519,Z7245,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z5305 u60 60),(R (R Z7764 u28 28) u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5810 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6911,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3764,(R Z7357 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4388 u107 107),Z7483,(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5411 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1869 u116 116),(R u58 Z6589 58),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2852,Z7050,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z330 71),(R Z4666 u60 60),Z7604,(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5645 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z6774,Z2052,Z2052⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7165 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z5039,Z7712,(R u12 Z553 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5752 u60 60),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,Z6851,Z2310,Z2310⟩,⟨Z3595,(R Z7263 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5343 u26 26) u107 107),(R Z7780 u116 116),(R u71 Z749 71)⟩,⟨Z1750,(R Z5835 u60 60),Z1750,Z1750⟩,⟨(R u121 Z2538 121),Z6938,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3826,Z7398,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4462 u60 60),(R Z7512 u28 28),(R Z164 u20 20)⟩,⟨Z1036,(R Z5530 u60 60),Z1036,Z1036⟩,⟨Z1920,Z6720,Z1920,Z1920⟩,⟨Z2872,Z7075,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z362 71),(R Z4716 u60 60),Z7631,(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R Z5668 u42 42),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2075,(R Z6791 u116 116),Z2075,Z2075⟩,⟨Z3357,Z7194,Z3357,Z3357⟩⟩,⟨⟨Z631,(R Z5197 u26 26),(R Z7730 u116 116),Z631⟩,⟨Z1594,(R (R Z5772 u42 42) u60 60),Z1594,Z1594⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6867 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3647,(R Z7281 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z805 u76 76),(R Z5359 u26 26),Z7799,(R Z805 u76 76)⟩,⟨Z1773,(R Z5859 u50 50),Z1773,Z1773⟩,⟨Z2619,(R Z6972 u28 28),Z2619,Z2619⟩,⟨(R Z3966 u60 60),Z7425,(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R Z7450 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5382 u26 26) u107 107),(R Z7828 u116 116),Z864⟩,⟨Z1824,(R u58 Z6173 58),Z1824,Z1824⟩,⟨(R (R (R Z2688 u20 20) u50 50) u60 60),(R Z7000 u28 28),(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R (R Z2688 u20 20) u50 50) u60 60)⟩⟩,⟨⟨Z269,(R Z4562 u42 42),Z7554,Z269⟩,⟨Z1075,Z5590,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4978,Z7659,(R u65 Z430 65)⟩,⟨Z1316,Z5699,Z1316,Z1316⟩,⟨(R u110 Z2175 110),Z6817,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3452,Z7224,Z3452,Z3452⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z5275 u42 42) u60 60),(R (R Z7752 u28 28) u116 116),(R u110 Z682 110)⟩,⟨(R Z1657 u128 128),(R (R Z5794 u60 60) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2448 u107 107),Z6893,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3738,(R Z7305 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4288 u26 26),Z7470,(R u1 Z37 1)⟩,⟨Z910,(R Z5398 u26 26),(R Z7849 u116 116),Z910⟩,⟨Z1846,(R (R u58 Z6341 58) u116 116),Z1846,Z1846⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7029 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4628 u50 50),(R Z7588 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5630 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6760,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7152,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z493,(R Z5010 u60 60),(R Z7691 u28 28),Z493⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5724 u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u12 Z2260 12),(R Z6839 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3531,(R Z7249 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5327 u26 26),(R (R Z7768 u28 28) u116 116),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5814 u60 60) u107 107),Z1712,Z1712⟩,⟨(R u110 Z2481 110),Z6919,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3793,Z7363,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4404,(R Z7488 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z5415 u26 26) u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1885,(R u58 Z6661 58),Z1885,Z1885⟩,⟨Z2856,Z7056,Z2856,Z2856⟩⟩,⟨⟨Z334,(R Z4680 u50 50),Z7615,Z334⟩,⟨(R u71 Z1172 71),(R Z5652 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z6779,Z2057,Z2057⟩,⟨Z3318,Z7173,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z561 12),(R Z5044 u50 50),Z7717,(R u12 Z561 12)⟩,⟨(R u27 Z1554 27),(R (R Z5757 u42 42) u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6855,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3614,Z7267,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z770 12),(R Z5347 u26 26),Z7784,(R u12 Z770 12)⟩,⟨Z1755,(R (R Z5841 u50 50) u60 60),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6942,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z7411,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4472,Z7518,(R Z189 u76 76)⟩,⟨Z1046,(R (R Z5549 u42 42) u60 60),Z1046,Z1046⟩,⟨Z1924,Z6724,Z1924,Z1924⟩,⟨Z2876,Z7079,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z366 71),(R Z4730 u60 60),Z7637,(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5673 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2079,Z6795,Z2079,Z2079⟩,⟨Z3375,Z7198,Z3375,Z3375⟩⟩,⟨⟨Z641,(R (R Z5202 u26 26) u50 50),(R Z7735 u28 28),Z641⟩,⟨(R Z1602 u91 91),(R (R Z5776 u42 42) u50 50),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6871,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3668,(R Z7285 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5363 u26 26) u42 42),(R Z7806 u116 116),(R Z809 u76 76)⟩,⟨Z1791,(R Z5864 u60 60),Z1791,Z1791⟩,⟨(R (R Z2634 u49 49) u59 59),Z6978,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨(R Z4060 u26 26),Z7431,(R Z4060 u26 26),(R Z4060 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4262 u26 26),Z7455,(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R (R Z5386 u26 26) u107 107),Z7833,(R u84 Z892 84)⟩,⟨Z1828,(R u58 Z6209 58),Z1828,Z1828⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z7007 u116 116),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩⟩,⟨⟨Z289,(R (R Z4584 u42 42) u60 60),Z7561,Z289⟩,⟨Z1082,Z5597,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6747,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7132 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z472,Z4986,Z7667,Z472⟩,⟨(R (R Z1336 u94 94) u122 122),Z5704,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2194,Z6822,Z2194,Z2194⟩,⟨Z3491,Z7229,Z3491,Z3491⟩⟩,⟨⟨Z689,(R Z5290 u60 60),(R Z7756 u28 28),Z689⟩,⟨(R u1 Z1666 1),(R Z5799 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u107 107),(R Z6899 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3754,Z7326,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4300 u26 26),Z7474,(R u1 Z41 1)⟩,⟨(R u84 Z944 84),(R Z5402 u26 26),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1853,(R u58 Z6457 58),Z1853,Z1853⟩,⟨Z2826,Z7038,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4642 u60 60),(R Z7594 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5635,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6764,Z2030,Z2030⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7156 u116 116),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5022 u107 107),Z7698,(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5737,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2285,(R Z6843 u28 28),Z2285,Z2285⟩,⟨Z3550,(R Z7253 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5334 u26 26) u50 50),Z7772,(R u71 Z733 71)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5818,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2487,Z6924,Z2487,Z2487⟩,⟨Z3800,Z7372,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4422,Z7496,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5511 u42 42),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1898,(R (R u58 Z6701 58) u116 116),Z1898,Z1898⟩,⟨Z2860,Z7061,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z338 7),(R Z4690 u50 50),Z7620,(R u7 Z338 7)⟩,⟨Z1184,(R Z5657 u50 50),Z1184,Z1184⟩,⟨Z2064,(R Z6783 u28 28),Z2064,Z2064⟩,⟨Z3327,Z7182,Z3327,Z3327⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5049 u60 60),(R Z7721 u116 116),(R (R u12 Z571 12) u28 28)⟩,⟨(R u27 Z1560 27),(R Z5761 u42 42),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2332,Z6859,Z2332,Z2332⟩,⟨Z3618,Z7273,Z3618,Z3618⟩⟩,⟨⟨(R u12 Z777 12),(R Z5351 u26 26),(R Z7789 u116 116),(R u12 Z777 12)⟩,⟨Z1760,Z5846,Z1760,Z1760⟩,⟨Z2556,Z6950,Z2556,Z2556⟩,⟨Z3875,Z7415,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4484,Z7533,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5570 u60 60),Z1053,Z1053⟩,⟨Z1937,Z6728,Z1937,Z1937⟩,⟨Z2885,(R Z7085 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z370 71),Z4934,(R Z7643 u28 28),(R u71 Z370 71)⟩,⟨Z1224,(R (R Z5678 u60 60) u107 107),Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z7203,Z3384,Z3384⟩⟩,⟨⟨Z649,(R Z5233 u60 60),(R (R Z7739 u28 28) u116 116),Z649⟩,⟨Z1606,(R Z5780 u42 42),Z1606,Z1606⟩,⟨Z2402,Z6875,Z2402,Z2402⟩,⟨Z3675,Z7291,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),(R Z5369 u26 26),Z7812,(R u1 Z817 1)⟩,⟨Z1803,(R Z5871 u60 60),Z1803,Z1803⟩,⟨Z2655,Z6983,Z2655,Z2655⟩,⟨Z4104,Z7438,Z4104,Z4104⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38240 ok38240)
