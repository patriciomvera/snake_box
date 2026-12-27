import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s25463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351037157387) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 9371972915721065496640) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 6051225691885624573972) (lf 119311307415701) (lf 119311307415701)) (lf 3547567)) (node (node (lf 1269899) (lf 139646433034264) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 738671711003901972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17047478490) (lf 6125057705276382412822) (lf 17047478490) (lf 17047478490)) (lf 3350935)) (node (node (lf 48930482233365) (lf 126455380754476) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551866551) (lf 7010456377123196321800) (lf 140200551866551) (lf 140200551866551)) (node (lf 8121032807) (lf 8560172043696106668064) (lf 8121032807) (lf 8121032807)) (lf 3473785)) (node (node (lf 12013887651) (lf 1144014369366540342) (lf 12013887651) (lf 12013887651)) (node (lf 15436669062) (lf 8781695088973470040072) (lf 15436669062) (lf 15436669062)) (node (lf 958517) (lf 8560289140584953397286) (lf 958517) (lf 958517)) (lf 425991))) (node (node (node (lf 1597575) (lf 17046683659) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 16643981384) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 7305649324896429572116) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 95668115947654) (lf 17046683672) (lf 95668115947654) (lf 95668115947654)) (node (lf 9076626847213796245654) (lf 1103490773510832196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 891813891356016662) (lf 1876069) (lf 1876069)) (lf 3457353)) (node (node (lf 2214813709) (lf 12482723892) (lf 2214813709) (lf 2214813709)) (node (lf 106115691421857) (lf 828752500516749320) (lf 106115691421857) (lf 106115691421857)) (node (lf 15973564586) (lf 7969759141945038684196) (lf 15973564586) (lf 15973564586)) (lf 3539327)) (node (node (lf 1368103) (lf 9371981917422762115126) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 8560181059691454447664) (lf 16712130791) (lf 16712130791)) (lf 100064886964278))) (node (node (node (lf 11074084997) (lf 100059182432280) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (node (lf 16644776148) (lf 7231916391796985692180) (lf 16644776148) (lf 16644776148)) (lf 3309863)) (node (node (lf 12013723795) (lf 819749695953223724) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8190984947447971807240) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099005867797004484) (lf 828752501724708890) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3178841)) (node (node (lf 6375596059) (lf 1117009263874179124) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8191102041038283653128) (lf 5033746499) (lf 5033746499)) (node (lf 17114718439) (lf 8560145024297365651492) (lf 17114718439) (lf 17114718439)) (lf 125353386082328)) (node (node (lf 3288653833) (lf 9371900854828492554298) (lf 3288653833) (lf 3288653833)) (node (lf 14832672909) (lf 7305631306099873546252) (lf 14832672909) (lf 14832672909)) (node (lf 1121531563521802424) (lf 1071965575314260038) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12483387450))) (node (node (node (lf 1630343) (lf 981886979388424216) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867162) (lf 8781695095570539806740) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717)) (node (node (lf 84022336846697872777953286) (lf 1144008871808401452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 6051207670890045292552) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777063) (lf 8560027928508030550048) (lf 131407277777063) (lf 131407277777063)) (lf 3457383)) (node (node (lf 4362346521) (lf 1144040757645852724) (lf 4362346521) (lf 4362346521)) (node (lf 125908377182403) (lf 1044936277747367944) (lf 125908377182403) (lf 125908377182403)) (node (lf 679987) (lf 855785095410728998) (lf 679987) (lf 679987)) (lf 981879286095626284)) (node (node (lf 102815948431523) (lf 1144019866924679232) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 828755799320117260) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529086) (lf 1138760)))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 1026937269984591944) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 7453178241490100633620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 3020038157) (lf 1035944469373550616) (lf 3020038157) (lf 3020038157)) (node (lf 101717107957927) (lf 1103478676735262756) (lf 101717107957927) (lf 101717107957927)) (node (lf 139652943790238) (lf 7969732112650693017622) (lf 139652943790238) (lf 139652943790238)) (lf 3522881)) (node (node (lf 10330573015638421438472) (lf 9371972904725949218860) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200551833759) (lf 6051252706886319079432) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258185) (lf 8191327234213792120864) (lf 7047258185) (lf 7047258185)) (lf 3219847)) (node (node (lf 55528894275619) (lf 8486457137089800208438) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 1044936280029069354) (lf 2023543) (lf 2023543)) (lf 125351036878859))) (node (node (node (lf 1335443) (lf 1144039659006836836) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 1117019159478976584) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 8781388850795878055956) (lf 66526426882121) (lf 66526426882121)) (lf 3326231)) (node (node (lf 2214731785) (lf 837764092583641132) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 1103500669518282826) (lf 12886417590) (lf 12886417590)) (node (lf 59930430971941) (lf 8560172038198548529174) (lf 59930430971941) (lf 59930430971941)) (lf 3244363)) (node (node (lf 6241394709) (lf 12885426228) (lf 6241394709) (lf 6241394709)) (node (lf 106115557171377) (lf 7453223270889304653832) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 9328558104)) (node (node (lf 6912663591) (lf 105565599039546) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 6051225687487578062860) (lf 14698504387) (lf 14698504387)) (node (lf 16577781943) (lf 972881985465417790) (lf 16577781943) (lf 16577781943)) (lf 1035927979182309430))) (node (node (node (lf 13221601413) (lf 125351036878872) (lf 13221601413) (lf 13221601413)) (node (lf 3288702993) (lf 15301640278) (lf 3288702993) (lf 3288702993)) (node (lf 52232909840411) (lf 8560081965106489327636) (lf 52232909840411) (lf 52232909840411)) (lf 3522857)) (node (node (lf 7748434236364146507923) (lf 7822257251347178405932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 6124985639985762959368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 10805829787) (lf 126450683002932) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 828759097586614280) (lf 15235326147) (lf 15235326147)) (node (lf 1958065) (lf 8191246171619522560036) (lf 1958065) (lf 1958065)) (lf 139647037456408)) (node (node (lf 7046832165) (lf 119859250413626) (lf 7046832165) (lf 7046832165)) (node (lf 7449731147) (lf 6493992581253686394892) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 1071975470918910040) (lf 1007675) (lf 1007675)) (lf 1116994971498381370))) (node (node (node (lf 4899086345) (lf 105557948629016) (lf 4899086345) (lf 4899086345)) (node (lf 12282388627) (lf 139654620758136) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 7010456384819777716246) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 100615985488019) (lf 8412670155297269645356) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251522628260181950494) (lf 828744803935240200) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 7969741125347505913888) (lf 131407143297191) (lf 131407143297191)) (lf 3342703)) (node (node (lf 12886220958) (lf 8043618185729653817398) (lf 12886220958) (lf 12886220958)) (node (lf 125908377182341) (lf 8560145008904202862600) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007251) (lf 972878685722574886) (lf 2007251) (lf 2007251)) (lf 100059182432267)) (node (node (lf 12550758563) (lf 981890277923536960) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726248130400632900) (lf 7969786150348663422988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140203773386943) (lf 116557561380948)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 125351037157448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 6493974571253223391252) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 253969) (lf 704536) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 1103512761596231716) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504023779) (lf 7231871356900223533078) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 120409073901723) (lf 100061329932340) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751483038) (lf 7231844327605877866504) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16712016103) (lf 828753601907441700) (lf 16712016103) (lf 16712016103)) (lf 3441021)) (node (node (lf 55528894341157) (lf 1144014369366655030) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 828743704692031500) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147447) (lf 972878686393663536) (lf 8121147447) (lf 8121147447)) (lf 136348770959412))) (node (node (node (lf 872488965) (lf 94561490010136) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 1035944469373567060) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 7231871355800711905300) (lf 48933972287513) (lf 48933972287513)) (lf 3277083)) (node (node (lf 1543675923) (lf 981879282806980652) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 5534653800828964536328) (lf 16644571321) (lf 16644571321)) (node (lf 107598678076773038304280612) (lf 6125039693076896153626) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375445)) (node (node (lf 1279072873453092876) (lf 589876) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 869299194305118384) (lf 6272640657369000624136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1648386740299874350) (lf 855785095276511268) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 9060286488)) (node (node (lf 819750800901554310) (lf 981886979388538938) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810635) (lf 7305604284502109274124) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 972885284000301124) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 102263910105146))) (node (node (node (lf 1105927) (lf 837769590141796376) (lf 1105927) (lf 1105927)) (node (lf 12953460911) (lf 1035953265466703958) (lf 12953460911) (lf 12953460911)) (node (lf 104576584816600607743361050) (lf 999900282278887444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391789)) (node (node (lf 5704458261) (lf 9371783753541599313964) (lf 5704458261) (lf 5704458261)) (node (lf 846779546229620890) (lf 7305577260705321746440) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029808136231) (lf 882806692369694746) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 10671579287) (lf 1144034160575987764) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 7969786148149640167432) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 8560289139485441769508) (lf 974947) (lf 974947)) (lf 819749699509993516)) (node (node (lf 1333122666856742920) (lf 136351925076026) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1728595) (lf 7453223273088327909388) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 8560289157077627813956) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 12885426187))) (node (node (node (lf 9195012228) (lf 12885426200) (lf 9195012228) (lf 9195012228)) (node (lf 29140480991253) (lf 134704670924888) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853205) (lf 8559982887014198624278) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 819742003734659206) (lf 11543429164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117051) (lf 7453160220494521352200) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076843046387410583718) (lf 855785095008075808) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627)) (node (node (lf 2886000675) (lf 864791188845625398) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 7969885227341442498568) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 8560145025396877279270) (lf 2023603) (lf 2023603)) (lf 105562444922932)) (node (node (lf 26941055131661) (lf 1144019866924793920) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400518164) (lf 6124994653782087483412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140203706269886) (lf 1026937269984591883)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1035947767908483144) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 8191075026037589147668) (lf 65426780905495) (lf 65426780905495)) (lf 3260687)) (node (node (lf 1433739) (lf 14630469656) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 1103490772168654896) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892579) (lf 7231916392896497319958) (lf 1892579) (lf 1892579)) (lf 3227975)) (node (node (lf 981886983952621706) (lf 102259413696564) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738356162593) (lf 8560009900915381501960) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040681643) (lf 8560036937906308562980) (lf 16040681643) (lf 16040681643)) (lf 3359103)) (node (node (lf 125355869642914) (lf 136351656640566) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098123534404) (lf 7453151215494289850380) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7986798679) (lf 7305793455477668479024) (lf 7986798679) (lf 7986798679)) (lf 837769595577647158))) (node (node (node (lf 2483200005) (lf 981879282806915096) (lf 2483200005) (lf 2483200005)) (node (lf 12819226795) (lf 9371927890719907987540) (lf 12819226795) (lf 12819226795)) (node (lf 12691900403601495457816) (lf 8560036929110215540756) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3440925)) (node (node (lf 10403094675) (lf 1144008871808237612) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 828739306377019400) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108474425541) (lf 7969714100451206758426) (lf 128108474425541) (lf 128108474425541)) (lf 3490133)) (node (node (lf 4228128799) (lf 116554004594740) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 7231871349203642138632) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1958063) (lf 972878685588357156) (lf 1958063) (lf 1958063)) (lf 119856096296984)) (node (node (lf 8486322024707295297670) (lf 954865381355978810) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722061) (lf 6051252709085342334988) (lf 14832722061) (lf 14832722061)) (node (lf 136905775325369) (lf 909835988728627270) (lf 136905775325369) (lf 136905775325369)) (lf 102263910219834))) (node (node (node (lf 581639) (lf 1026920777309929496) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 126458467762266) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 8560199058696801173524) (lf 122610245066955) (lf 122610245066955)) (lf 3309873)) (node (node (lf 14228299922) (lf 981879282807144492) (lf 14228299922) (lf 14228299922)) (node (lf 12953559213) (lf 8559955857719852957704) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563847118569510) (lf 828752502127362080) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424613)) (node (node (lf 14966579351) (lf 17046683700) (lf 14966579351) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 891813890416492552) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007699) (lf 828759099599880230) (lf 1007699) (lf 1007699)) (lf 954857688331354156)) (node (node (lf 10994466657705893576714) (lf 9371981919621785370682) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698586323) (lf 8781388846397831544844) (lf 14698586323) (lf 14698586323)) (node (lf 16376365244) (lf 8560262138778398425162) (lf 16376365244) (lf 16376365244)) (lf 116553870278667))) (node (node (node (lf 221195) (lf 116553870278680) (lf 221195) (lf 221195)) (node (lf 1387172460461588500) (lf 1103500665089097736) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 7231844335302459260950) (lf 69825364451415) (lf 69825364451415)) (lf 3211583)) (node (node (lf 18143619768329) (lf 1144008871808516140) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117039) (lf 5903651732698609958920) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500755045) (lf 999900283084193824) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 15235063971) (lf 8486367065097252634678) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 8191327221019652587528) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108019663920054450) (lf 8191246172719034187814) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 5771788299)) (node (node (lf 11068262641749675245580) (lf 125357211287616) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510330785941) (lf 7010438369321756573716) (lf 121510330785941) (lf 121510330785941)) (lf 3326211) (lf 1106006))))) (node (node (node (node (node (lf 548869) (lf 126452897726550) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 9371981922920320254016) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 6125012668180596998164) (lf 121510330671253) (lf 121510330671253)) (lf 3383707)) (node (node (lf 1400971) (lf 116554004594712) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 1103489670777962516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967062686) (lf 6493992586751244533782) (lf 14967062686) (lf 14967062686)) (lf 3375425)) (node (node (lf 48929945329673) (lf 136350985551916) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866543) (lf 7305604282303086018568) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274569) (lf 7969885240535582031904) (lf 7047274569) (lf 7047274569)) (lf 3506553)) (node (node (lf 15235113123) (lf 8043735279319965663286) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 5534689831825006821388) (lf 126457193447558) (lf 126457193447558)) (node (lf 2040053) (lf 8781650069469870669862) (lf 2040053) (lf 2040053)) (lf 1105972))) (node (node (node (lf 1204363) (lf 1035953267949748324) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 17046683720) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 7969732111551181389844) (lf 48934106603593) (lf 48934106603593)) (lf 3227927)) (node (node (lf 1140957193) (lf 1035953265466703896) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1103500669115629636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 59930162520133) (lf 999900282413105174) (lf 59930162520133) (lf 59930162520133)) (lf 3490121)) (node (node (lf 6241394715) (lf 1144016568389681204) (lf 6241394715) (lf 6241394715)) (node (lf 106115691389105) (lf 7010501413119470108680) (lf 106115691389105) (lf 106115691389105)) (node (lf 15168258218) (lf 828759099465662500) (lf 15168258218) (lf 15168258218)) (lf 9059893259)) (node (node (lf 3154436131) (lf 864793387868880954) (lf 3154436131) (lf 3154436131)) (node (lf 12175256455500754599946) (lf 6051207673089068548108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130743) (lf 8191327243009885143088) (lf 16712130743) (lf 16712130743)) (lf 12214255627))) (node (node (node (lf 13221568645) (lf 4832264216) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 9371981933915436531796) (lf 1450033) (lf 1450033)) (node (lf 2031833) (lf 7305703368091958116372) (lf 2031833) (lf 2031833)) (lf 3375401)) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 5534689829625983565832) (lf 103916399648939) (lf 103916399648939)) (node (lf 1099005867797004452) (lf 7305649328194964455450) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342681)) (node (node (lf 4228112407) (lf 1144030862041055284) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8560036922513145774088) (lf 13356277955) (lf 13356277955)) (node (lf 17114718383) (lf 7305793448880598712356) (lf 17114718383) (lf 17114718383)) (lf 126452897726488)) (node (node (lf 7046832167) (lf 12482953274) (lf 7046832167) (lf 7046832167)) (node (lf 120959836651660) (lf 7969714092754625363980) (lf 120959836651660) (lf 120959836651660)) (node (lf 1121530463204868280) (lf 1044946176573243466) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1026922976333217803))) (node (node (node (lf 1122313) (lf 12482723864) (lf 1122313) (lf 1122313)) (node (lf 3691405331) (lf 139653278580836) (lf 3691405331) (lf 3691405331)) (node (lf 999920078253801626) (lf 6051225692985136201750) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506485)) (node (node (lf 84023517438318590189256710) (lf 954857684774584364) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956087) (lf 6124994647185017716744) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805324288199) (lf 8781388857392947822624) (lf 135805324288199) (lf 135805324288199)) (lf 3539303)) (node (node (lf 12886220958) (lf 837769591081353270) (lf 12886220958) (lf 12886220958)) (node (lf 15369674949) (lf 1071957875511640072) (lf 15369674949) (lf 15369674949)) (node (lf 111830139851395718072385586) (lf 882806693175001126) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085067)) (node (node (lf 11611234467) (lf 116561118134336) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 7969759128750899150860) (lf 981901281160872082) (lf 981901281160872082)) (lf 14093884496544902398014) (lf 126452897726536)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 1035944469373550664) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 7969687075554907602964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 9887652990688889487364) (lf 1117009263874179096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 101166076616740) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 8560027923010472411158) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 1269787) (lf 837769590141796404) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 6125039683181291503624) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8121032777) (lf 8560262115688654241824) (lf 8121032777) (lf 8121032777)) (lf 3375485)) (node (node (lf 3557138469) (lf 12214517814) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 6124985642184786214924) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523817079) (lf 855785096081817648) (lf 8523817079) (lf 8523817079)) (lf 125353654517812))) (node (node (node (lf 1597587) (lf 1117019160754192486) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1144040757645852744) (lf 7449468967) (lf 7449468967)) (node (lf 48934106505241) (lf 6272640663966070390804) (lf 48934106505241) (lf 48934106505241)) (lf 3408153)) (node (node (lf 3288473609) (lf 94562832252972) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1103503968992739416) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731139018789) (lf 8560262110191096102934) (lf 57731139018789) (lf 57731139018789)) (lf 3260747)) (node (node (lf 6241394701) (lf 116553870278708) (lf 6241394701) (lf 6241394701)) (node (lf 106115557171361) (lf 7969732104954111623176) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438291535) (lf 7453277329477995986980) (lf 69826438291535) (lf 69826438291535)) (lf 100064886702104)) (node (node (lf 88859811120685952352403462) (lf 8412580091001303466042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 6125012663782550487052) (lf 1663171) (lf 1663171)) (node (lf 2039929) (lf 1044939579503476798) (lf 2039929) (lf 2039929)) (lf 1116992772475125814))) (node (node (node (lf 11074183301) (lf 126450682724376) (lf 11074183301) (lf 11074183301)) (node (lf 4362477585) (lf 15435874390) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825608357357961290) (lf 8781442893991406600212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195179)) (node (node (lf 1220629) (lf 8043618180232095678508) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 6493920521460625080328) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61029942616135) (lf 7305658335394219212826) (lf 61029942616135) (lf 61029942616135)) (lf 3490139)) (node (node (lf 10805829783) (lf 14630469684) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 7231916385199915925512) (lf 13624729795) (lf 13624729795)) (node (lf 1908913) (lf 8560181053094384680996) (lf 1908913) (lf 1908913)) (lf 94561490010123)) (node (node (lf 7046733833) (lf 9371927876426256826426) (lf 7046733833) (lf 7046733833)) (node (lf 6375989319) (lf 828752500785184780) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 7969885260326791331908) (lf 1007725) (lf 1007725)) (lf 1144016568389681163))) (node (node (node (lf 4899151881) (lf 954868679756480536) (lf 4899151881) (lf 4899151881)) (node (lf 12550824099) (lf 9150621013826612281444) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 7231817313704694988822) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 86871553228934) (lf 8486457131592242069548) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405495) (lf 7010438362724686807048) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266394310) (lf 8191102054232423186464) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)) (node (node (lf 1573025) (lf 102266795671606) (lf 1573025) (lf 1573025)) (node (lf 1026937276495052932) (lf 7305793433487435923464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 999900283486847014) (lf 2007219) (lf 2007219)) (lf 100064886702132)) (node (node (lf 6862972516324592599178) (lf 12885606464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102762974726248130400632852) (lf 1044936278015803404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204243271902) (lf 981901273039798283)))) (node (node (node (node (lf 1138821) (lf 15301640203) (lf 1138821) (lf 1138821)) (node (lf 846773498580123788) (lf 139646433149000) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48934106488855) (lf 828750302298767380) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 385041) (lf 125351037157400) (lf 385041) (lf 385041)) (node (lf 105015642841255) (lf 134702523793446) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876195) (lf 7305658333195195957270) (lf 1876195) (lf 1876195)) (lf 3342661)) (node (node (lf 120409073868947) (lf 12214255668) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588483047582) (lf 7305631303900850290696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712016101) (lf 7305658340891777351716) (lf 16712016101) (lf 16712016101)) (lf 3473789)) (node (node (lf 125905692565667) (lf 119858981978166) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 7010429357724455305228) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800679) (lf 999900284157935664) (lf 8523800679) (lf 8523800679)) (lf 139646432870411))) (node (node (node (lf 1409359877) (lf 819749693805658136) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 1117009263874195540) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 7305658332095684329492) (lf 66526426865689) (lf 66526426865689)) (lf 3293467)) (node (node (lf 5570207763) (lf 11543150636) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (node (lf 107598678058756990325784612) (lf 6493974574551758274586) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391829)) (node (node (lf 1302559) (lf 125351037042740) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 6494001586253917896712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13503584176538181550126) (lf 882806693040783396) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9328721944)) (node (node (lf 1035923583015338118) (lf 12482838586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663117) (lf 7453178237092054122508) (lf 1663117) (lf 1663117)) (node (lf 1693419988130267224) (lf 999906881764573252) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 954865381221548043))) (node (node (node (lf 73735) (lf 864791188308672536) (lf 73735) (lf 73735)) (node (lf 12953460909) (lf 1144039658134208598) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825607806998102042) (lf 7305793440084505690132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440941)) (node (node (lf 46732801155093) (lf 105564659515436) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 7453151213295266594824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798918) (lf 891813891624452122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 12819095707) (lf 15301640244) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692867) (lf 8560081958509419560968) (lf 46734143692867) (lf 46734143692867)) (node (lf 974931) (lf 8781650068370359042084) (lf 974931) (lf 974931)) (lf 837764092583575563)) (node (node (lf 1333122667527831560) (lf 139650460008506) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839167571) (lf 7969732107153134878732) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 8560262136579375169606) (lf 2007261) (lf 2007261)) (lf 1026926277485690944))) (node (node (node (lf 1122438) (lf 1026926274868150296) (lf 1122438) (lf 1122438)) (node (lf 1387172460461703204) (lf 1103464381204840456) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1810651) (lf 6051252714582900473878) (lf 1810651) (lf 1810651)) (lf 3440955)) (node (node (lf 18143619768341) (lf 1026915279752052780) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372719) (lf 7969669054559328321544) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266164902) (lf 882806692772347936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506547)) (node (node (lf 11208532131) (lf 864791189785149494) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 8191246156226359771144) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 7305793449980110340134) (lf 1859795) (lf 1859795)) (lf 9328721972)) (node (node (lf 24741897609229) (lf 119859653066816) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237843) (lf 6272568606372032331796) (lf 121510599237843) (lf 121510599237843)) (lf 3195139) (lf 1035944471588290644)))) (node (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 1144034160575987784) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 8560009907512451268628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293455)) (node (node (lf 1302663) (lf 15301640216) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 1103500667773452336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007331) (lf 7969786155846221561878) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 981886983751221386) (lf 954865381221548084) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926223028272) (lf 6125057697579801018376) (lf 175926223028272) (lf 175926223028272)) (node (lf 15235375275) (lf 6494019616045590200356) (lf 15235375275) (lf 15235375275)) (lf 3383707)) (node (node (lf 125355399856260) (lf 139650191573046) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527523827993837576) (lf 7969660049559096819724) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647)) (lf 954863182198259723))) (node (node (node (lf 4630683653) (lf 11543085080) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 16644776148) (lf 8781397857995132813332) (lf 16644776148) (lf 16644776148)) (lf 3490077)) (node (node (lf 12013707411) (lf 6863008545114027376684) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 7010393326728413020168) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108474425509) (lf 8560009910810986151962) (lf 128108474425509) (lf 128108474425509)) (lf 3539285)) (node (node (lf 6375612447) (lf 14227767348) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7305658325498614562824) (lf 1597507) (lf 1597507)) (node (lf 17114718439) (lf 999900283352629284) (lf 17114718439) (lf 17114718439)) (lf 1105944)) (node (node (lf 3288653861) (lf 8043735281518988918842) (lf 3288653861) (lf 3288653861)) (node (lf 1810629) (lf 6125039685380314759180) (lf 1810629) (lf 1810629)) (node (lf 136904835801273) (lf 972886383511928902) (lf 136904835801273) (lf 136904835801273)) (lf 981886979388424203))) (node (node (node (lf 1122439) (lf 1144014369366392856) (lf 1122439) (lf 1122439)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 8191327227616722354196) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 116558232961156) (lf 11543314476) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565801365676) (lf 8781316786604770230280) (lf 105565801365676) (lf 105565801365676)) (node (lf 128108608643271) (lf 7231862355198526914592) (lf 128108608643271) (lf 128108608643271)) (lf 3457381)) (node (node (lf 14966841503) (lf 1035953265466703924) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 909828288926007304) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007667) (lf 7305703377987562766374) (lf 1007667) (lf 1007667)) (lf 94563771711499)) (node (node (lf 10994520702000933650442) (lf 105558888218688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916739) (lf 828753600296828940) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 8560289168072744091736) (lf 2089087) (lf 2089087)) (lf 9060401224))) (node (node (node (lf 352267) (lf 589848) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 1103463281961631756) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 7305631311597431685142) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277119)) (node (node (lf 48930482233367) (lf 119858310889516) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117023) (lf 6051225685288554807304) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731273498697) (lf 1044936279357980704) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 11476983971) (lf 981884780365283382) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 8560262102494514708488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991349) (lf 8560181054193896308774) (lf 991349) (lf 991349)) (lf 9328836660)) (node (node (lf 11068532859376786292772) (lf 126456722931776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 7231799298206673846292) (lf 117112149942421) (lf 117112149942421)) (lf 3350935) (lf 704523))))) (node (node (node (node (node (lf 155659) (lf 126453166162006) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 981901273039798344) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406084) (lf 828747003763834900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 1663115) (lf 14227767320) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 1103489670912180246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139652943790238) (lf 828752501456273430) (lf 139652943790238) (lf 139652943790238)) (lf 3408193)) (node (node (lf 48930482233353) (lf 139649520484396) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866527) (lf 7969687068957837836296) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500738633) (lf 8560181050895361425440) (lf 66527500738633) (lf 66527500738633)) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 5682263784414951669772) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007269) (lf 828759099868315690) (lf 2007269) (lf 2007269)) (lf 425995))) (node (node (node (lf 1335435) (lf 1117018061242564708) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 1117018059967332424) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 8191093040436098662420) (lf 66526426882133) (lf 66526426882133)) (lf 3277079)) (node (node (lf 2214731789) (lf 1144039658134208536) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1103509465208782916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930162520101) (lf 1044936278686892054) (lf 59930162520101) (lf 59930162520101)) (lf 3162443)) (node (node (lf 1812111373) (lf 105557948629044) (lf 1812111373) (lf 1812111373)) (node (lf 106115691389089) (lf 7231862342004387381256) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857051963562) (lf 7010555471708161441828) (lf 130857051963562) (lf 130857051963562)) (lf 94567328481304)) (node (node (lf 3691307043) (lf 864793388808405050) (lf 3691307043) (lf 3691307043)) (node (lf 1486230763019452426) (lf 7231799293808627335180) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783975) (lf 882809992917844030) (lf 17114783975) (lf 17114783975)) (lf 12214951990))) (node (node (node (lf 10000375941) (lf 5771788312) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 14630469718) (lf 4362477615) (lf 4362477615)) (node (lf 16644776148) (lf 7453277320681902964756) (lf 16644776148) (lf 16644776148)) (lf 3408169)) (node (node (lf 12013756563) (lf 9371765739143089799212) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 5682263782215928414216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1099004218327990436) (lf 7453223280784909303834) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359067)) (node (node (lf 6375596055) (lf 704564) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8781397851398063046664) (lf 13624713411) (lf 13624713411)) (node (lf 1958121) (lf 7969876235535350530084) (lf 1958121) (lf 1958121)) (lf 126453166161944)) (node (node (lf 7046750217) (lf 1026922976333447226) (lf 7046750217) (lf 7046750217)) (node (lf 5302214727) (lf 6125057699778824273932) (lf 5302214727) (lf 5302214727)) (node (lf 1040507) (lf 999917876880851032) (lf 1040507) (lf 1040507)) (lf 1026922978950807610))) (node (node (node (lf 4899020805) (lf 1035930175722176536) (lf 4899020805) (lf 4899020805)) (node (lf 12550856883) (lf 136354877866086) (lf 12550856883) (lf 12550856883)) (node (lf 990912328639266970) (lf 6125012669280108625942) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 84023517546408279848181766) (lf 8043735273822407524396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 6272568599774962565128) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 828753601639006240) (lf 128108608413863) (lf 128108608413863)) (lf 3285391)) (node (node (lf 1319070) (lf 7822257256844736544822) (lf 1319070) (lf 1319070)) (node (lf 14295801989) (lf 7453340364479616499720) (lf 14295801989) (lf 14295801989)) (node (lf 2023669) (lf 891813892429758502) (lf 2023669) (lf 2023669)) (lf 1026915282369413164)) (node (node (lf 12550774955) (lf 9150539929242110165056) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 828759097855049740) (lf 1744981) (lf 1744981)) (lf 140204310388959) (lf 139646433034251)))) (node (node (node (node (lf 548899) (lf 1026940568519524363) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 1144030862041055304) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 6051252713483388846100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326217)) (node (node (lf 11610988677) (lf 1144030862041055256) (lf 11610988677) (lf 11610988677)) (node (lf 105015777091735) (lf 1103486373316771876) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 6494001593950499291158) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 6107389979) (lf 100060390408244) (lf 6107389979) (lf 6107389979)) (node (lf 9371810785588751548590) (lf 828750301493461000) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15638257893) (lf 8560289137286418513952) (lf 15638257893) (lf 15638257893)) (lf 3391869)) (node (node (lf 6778363941) (lf 1026920777310191670) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 6272559594774731063308) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147495) (lf 882806693846089776) (lf 8121147495) (lf 8121147495)) (lf 126452897726516))) (node (node (node (lf 1597603) (lf 1144040758518464614) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1144050653250650184) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 6494001592850987663380) (lf 66526426882073) (lf 66526426882073)) (lf 3490073)) (node (node (lf 3288604689) (lf 954857684640104492) (lf 3288604689) (lf 3288604689)) (node (lf 16644513974) (lf 1103509466550960216) (lf 16644513974) (lf 16644513974)) (node (lf 59930162274341) (lf 8560289131788860375062) (lf 59930162274341) (lf 59930162274341)) (lf 3293515)) (node (node (lf 1279072873855795220) (lf 5771952180) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 106115557105825) (lf 8191093033839028895752) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291503) (lf 7969786163542802956324) (lf 69826438291503) (lf 69826438291503)) (lf 102263909990424)) (node (node (lf 127005338427555) (lf 8486367067296275890234) (lf 127005338427555) (lf 127005338427555)) (node (lf 1794251) (lf 6272586616372495335436) (lf 1794251) (lf 1794251)) (node (lf 13872496543863466164312) (lf 891820490707484740) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1144014369366392843))) (node (node (node (lf 13221666949) (lf 136347495333912) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 16643981398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961242) (lf 855785094202769428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309867)) (node (node (lf 3556941843) (lf 102266124582956) (lf 3556941843) (lf 3556941843)) (node (lf 855787295844221082) (lf 828743704423596040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029942616103) (lf 7969741122048971030554) (lf 61029942616103) (lf 61029942616103)) (lf 3211615)) (node (node (lf 12819112095) (lf 1026940568519524404) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 7305703361494888349704) (lf 14161600707) (lf 14161600707)) (node (lf 15973810352) (lf 8191327236412815376420) (lf 15973810352) (lf 15973810352)) (lf 94567328546860)) (node (node (lf 7046832137) (lf 125356808634426) (lf 7046832137) (lf 7046832137)) (node (lf 7449731143) (lf 7010501415318493364236) (lf 7449731143) (lf 7449731143)) (node (lf 1007709) (lf 8560181070686570725444) (lf 1007709) (lf 1007709)) (lf 1144016569262653498))) (node (node (node (lf 79791760533807327459983364) (lf 105558888153112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550824083) (lf 9371981942711529554020) (lf 12550824083) (lf 12550824083)) (node (lf 761947) (lf 7969687076654419230742) (lf 761947) (lf 761947)) (lf 3522871)) (node (node (lf 100065692762246) (lf 9150539918246993887276) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691405487) (lf 7231799291609604079624) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266394278) (lf 7305676353091263610912) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091)) (node (node (lf 2617548835) (lf 8412553067204515938358) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 7969876220142187741192) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 1044936279760633894) (lf 2023651) (lf 2023651)) (lf 102258474123275)) (node (node (lf 1417261) (lf 1026926274868330560) (lf 1417261) (lf 1417261)) (node (lf 102762974708232082422267924) (lf 5682272796012252938260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 140204243271870) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 14630469704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641470535) (lf 7305631310497920057364) (lf 52232641470535) (lf 52232641470535)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 126450683002904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 1103500667102363686) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789635) (lf 7969741119849947774998) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 837756402512576650) (lf 1035927976698888244) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371806279240076607646) (lf 7969714090555602108424) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136355080093924) (lf 7453232293481722200100) (lf 136355080093924) (lf 136355080093924)) (lf 3506557)) (node (node (lf 125905692565637) (lf 125356540198966) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 7231790286609372577804) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800663) (lf 1044936280431722544) (lf 8523800663) (lf 8523800663)) (lf 139647305891892))) (node (node (node (lf 4630585349) (lf 954857684640038936) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (node (lf 66526426767385) (lf 7453232284685629177876) (lf 66526426767385) (lf 66526426767385)) (lf 3375389)) (node (node (lf 1812127763) (lf 1035922479140732972) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 5903588682303826657288) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076771388835266596) (lf 828750302701420570) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597)) (node (node (lf 2214846491) (lf 126450682888244) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 828753600028393480) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1958119) (lf 891813892295540772) (lf 1958119) (lf 1958119)) (lf 116557561364504)) (node (node (lf 1035927981061849222) (lf 1026922976333332538) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832722117) (lf 7969687071156861091852) (lf 14832722117) (lf 14832722117)) (node (lf 136905775456473) (lf 1044942878038360132) (lf 136905775456473) (lf 136905775456473)) (lf 954865384912748602))) (node (node (node (lf 188423) (lf 954863182198259736) (lf 188423) (lf 188423)) (node (lf 105564995961004) (lf 1144050653250650198) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610379350171) (lf 7969885233938512265236) (lf 122610379350171) (lf 122610379350171)) (lf 3506477)) (node (node (lf 5704687637) (lf 8412580083304722071596) (lf 5704687637) (lf 5704687637)) (node (lf 12953559227) (lf 7969660047360073564168) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798886) (lf 8191210137324945391642) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 14966579355) (lf 15435874356) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 855785093397463048) (lf 55531042054213) (lf 55531042054213)) (node (lf 974899) (lf 8781695104366632828964) (lf 974899) (lf 974899)) (lf 94562832187403)) (node (node (lf 1400875) (lf 8486529196882861523002) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 8191093036038052151308) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 8560289158177139441734) (lf 2007229) (lf 2007229)) (lf 1035933476740448320))) (node (node (node (lf 1138699) (lf 1116998268757737496) (lf 1138699) (lf 1138699)) (node (lf 1387172460461703188) (lf 1103478674856214536) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810645) (lf 6493974572352735019030) (lf 1810645) (lf 1810645)) (lf 3506491)) (node (node (lf 13745439023113) (lf 1035922479141011500) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 8191029983444245594120) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870067985174806694) (lf 891813892027105312) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8560181037701221892104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 7969876236634862157862) (lf 1859763) (lf 1859763)) (lf 116553870114827)) (node (node (lf 59926403964941) (lf 8412697187890150195264) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530437) (lf 6493929535256949604372) (lf 119311307530437) (lf 119311307530437)) (lf 3227907) (lf 1144030862041055243)))) (node (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 15301640264) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 828752501322055700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223)) (node (node (lf 1433735) (lf 15435874328) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 1103509463866605616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859779) (lf 8191147084731138834454) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 8043618172539877081226) (lf 102260353220660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 6272631650169745866760) (lf 175926223028256) (lf 175926223028256)) (node (lf 15973761226) (lf 828755800930730020) (lf 15973761226) (lf 15973761226)) (lf 3408255)) (node (node (lf 1026915284114751620) (lf 8486529194683838267446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123534344) (lf 8191020978444014092300) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986667575) (lf 7969885249331675054128) (lf 7986667575) (lf 7986667575)) (lf 954863185889493046))) (node (node (node (lf 9463472261) (lf 1026915279751708696) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 1777876) (lf 7453250299084138692628) (lf 1777876) (lf 1777876)) (lf 3211559)) (node (node (lf 14161191059) (lf 819749695013699628) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 7305541231908302716936) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 125909316706469) (lf 6125057707475405668378) (lf 125909316706469) (lf 125909316706469)) (lf 3359063)) (node (node (lf 2080595991) (lf 1026937269984591924) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7453232278088559411208) (lf 4765294659) (lf 4765294659)) (node (lf 16040911023) (lf 1044936279626416164) (lf 16040911023) (lf 16040911023)) (lf 196619)) (node (node (lf 2617548809) (lf 116560715481146) (lf 2617548809) (lf 2617548809)) (node (lf 1613965) (lf 6493974566855176880140) (lf 1613965) (lf 1613965)) (node (lf 1121531563521933528) (lf 999907981276201030) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 12482723847))) (node (node (node (lf 1237127) (lf 864793387331960856) (lf 1237127) (lf 1237127)) (node (lf 3557187619) (lf 139652607492186) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 8560262109091584475156) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 14228299908) (lf 1035922479140896812) (lf 14228299908) (lf 14228299908)) (node (lf 1564735) (lf 5682272789415183171592) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 7305649331493499338784) (lf 128108608643239) (lf 128108608643239)) (lf 3539301)) (node (node (lf 1318945) (lf 1117018059967332404) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 972878683709308936) (lf 14295802051) (lf 14295802051)) (node (lf 811091) (lf 7969786164642314584102) (lf 811091) (lf 811091)) (lf 94567328825388)) (node (node (lf 102816082665643) (lf 981890277923422272) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 7305658327697637818380) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 8781695136252470034526) (lf 69826438225983) (lf 69826438225983)) (lf 119856096297032))) (node (node (node (lf 614411) (lf 125351037042712) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1103490769752735756) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 7969714098252183502870) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309887)) (node (node (lf 48929945346057) (lf 8486484153190006341676) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 6125012661583527231496) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047274597) (lf 7305766425083811184672) (lf 7047274597) (lf 7047274597)) (lf 3424633)) (node (node (lf 12013854883) (lf 12214403126) (lf 12013854883) (lf 12013854883)) (node (lf 13356253318) (lf 8781623031379431981064) (lf 13356253318) (lf 13356253318)) (node (lf 958565) (lf 8191327237512327004198) (lf 958565) (lf 958565)) (lf 119852807651339)) (node (node (lf 11068532857727317475340) (lf 136352327729216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237829) (lf 7969669061156398088212) (lf 121510599237829) (lf 121510599237829)) (lf 3449251) (lf 1138774))))) (node (node (node (node (node (lf 548875) (lf 139646433148939) (lf 548875) (lf 548875)) (node (lf 103915460059277) (lf 14227767368) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834406036) (lf 7305604288900155785236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 1155085) (lf 1026937269984591896) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 1103490771094913056) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17047478430) (lf 7231862349700968775702) (lf 17047478430) (lf 17047478430)) (lf 3440961)) (node (node (lf 10330573011789929414664) (lf 9150611975841031946284) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833775) (lf 8191047997842755108872) (lf 140200551833775) (lf 140200551833775)) (node (lf 8121032805) (lf 8560199065293870940192) (lf 8121032805) (lf 8121032805)) (lf 3187075)) (node (node (lf 1351717) (lf 8412670160794827784246) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 5903624713299868942348) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007253) (lf 7969786166841337839658) (lf 2007253) (lf 2007253)) (lf 1138740))) (node (node (node (lf 1597579) (lf 1144039658134208523) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 1144039658134208584) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 8560027921910960783380) (lf 48934106603545) (lf 48934106603545)) (lf 3293463)) (node (node (lf 3288473613) (lf 819749693805723692) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1103500669249847366) (lf 136902151184567) (lf 136902151184567)) (node (lf 59930430971973) (lf 8191210135125922136086) (lf 59930430971973) (lf 59930430971973)) (lf 3195211)) (node (node (lf 2214764557) (lf 981890277923356724) (lf 2214764557) (lf 2214764557)) (node (lf 106115691323553) (lf 7305649318299359805448) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693613) (lf 7231916400593078714404) (lf 7315693613) (lf 7315693613)) (lf 9060122648)) (node (node (lf 3691372583) (lf 8043645209526441345082) (lf 3691372583) (lf 3691372583)) (node (lf 12175256455500754599946) (lf 8559964867118130970636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114783927) (lf 891817192172601406) (lf 17114783927) (lf 17114783927)) (lf 1026920777309929483))) (node (node (node (lf 11074117765) (lf 426008) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 1117012562409111638) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 7969786154746709934100) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 14161240211) (lf 837764093523214380) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 5903624711100845686792) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099005867796758692) (lf 8560027925209495666714) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391835)) (node (node (lf 6375858207) (lf 125351037157428) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 828755799051681800) (lf 14161584323) (lf 14161584323)) (node (lf 16040927409) (lf 7969885242734605287460) (lf 16040927409) (lf 16040927409)) (lf 136348502523928)) (node (node (lf 3288637449) (lf 1144016568389910586) (lf 3288637449) (lf 3288637449)) (node (lf 6375989323) (lf 6272631652368769122316) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 1044953873154637912) (lf 1007707) (lf 1007707)) (lf 1035930178205564986))) (node (node (node (lf 1677860873) (lf 1144016568389681176) (lf 1677860873) (lf 1677860873)) (node (lf 12282388643) (lf 139653412798566) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 828747003898052630) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 84023517546408279781031942) (lf 116559775957036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 6493929528659879837704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 127008828350631) (lf 7305658338692754096160) (lf 127008828350631) (lf 127008828350631)) (lf 3309935)) (node (node (lf 12886220958) (lf 837769592020877366) (lf 12886220958) (lf 12886220958)) (node (lf 15369543813) (lf 8191210127429340741640) (lf 15369543813) (lf 15369543813)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267)) (lf 1035922481624170540)) (node (node (lf 12550791339) (lf 9371900858127027437632) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 7305703363693911605260) (lf 48933972254741) (lf 48933972254741)) (lf 140204310388927) (lf 139647305891912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640199) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123812) (lf 704584) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232775721031) (lf 6125039689778361270292) (lf 52232775721031) (lf 52232775721031)) (lf 3178765)) (node (node (lf 94567463469188) (lf 119852807929880) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107859607) (lf 1103503965503078436) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913024035) (lf 828753600967917590) (lf 6913024035) (lf 6913024035)) (lf 3195205)) (node (node (lf 85232590957989897410068490) (lf 954863182198259764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751548574) (lf 7010483398720960593928) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 136904835916005) (lf 6494001601647080685604) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 6778429477) (lf 1035927976699150390) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 6493920523659648335884) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 891813893100847152) (lf 8121147479) (lf 8121147479)) (lf 126453166161972))) (node (node (node (lf 7158066364012550996100) (lf 1144050654123114616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 14227783764) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 828753600833699860) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 1204243) (lf 94563771777068) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 5460866824533992112136) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280644) (lf 6051252716781923729434) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342667)) (node (node (lf 1279072873855795212) (lf 119852807815220) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115288670369) (lf 8560027915313891016712) (lf 106115288670369) (lf 106115288670369)) (node (lf 1648378493358686254) (lf 8560081973902582349860) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 105562444922904)) (node (node (lf 127005875298467) (lf 954865381221662778) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663173) (lf 828747003226963980) (lf 1663173) (lf 1663173)) (node (lf 1693419988264583272) (lf 909834889216999492) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 864793392365174842))) (node (node (node (lf 13221798021) (lf 139646432870424) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 17046683734) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357895706) (lf 972878684514615316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326251)) (node (node (lf 3556974613) (lf 8412553061706957799468) (lf 3556974613) (lf 3556974613)) (node (lf 855787295844155546) (lf 7010429355525432049672) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731273252903) (lf 828755800259641370) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 14966595743) (lf 1035947767908483124) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 7453277314084833198088) (lf 15235342531) (lf 15235342531)) (node (lf 1007735) (lf 8560262117887677497380) (lf 1007735) (lf 1007735)) (lf 819749693805658123)) (node (node (lf 1333122667527847972) (lf 126456320278586) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449862223) (lf 7305649320498383061004) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 8560262135479863541828) (lf 893021) (lf 893021)) (lf 12886007872))) (node (node (node (lf 9195012228) (lf 981890277923356696) (lf 9195012228) (lf 9195012228)) (node (lf 837769598262853778) (lf 9372063008604333998182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 761941) (lf 8191048005539336503318) (lf 761941) (lf 761941)) (lf 3359035)) (node (node (lf 100066162565254) (lf 981879282807259180) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691405471) (lf 7305586267904576503816) (lf 106115691405471) (lf 106115691405471)) (node (lf 8781695141208057757862) (lf 7305703374689027883040) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859)) (node (node (lf 2885984291) (lf 8486340043499488362550) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 8560172030501967134728) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635)) (lf 102263909990452)) (node (node (lf 26941055131685) (lf 1116998268757917760) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 5903633724897170210836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204243140798) (lf 14228217940)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 846773498580074636) (lf 1026940568519524424) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 7969714097152671875092) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 1302667) (lf 139646433148952) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 1103489672657010736) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 8191102048734865047574) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 981871590588432522) (lf 1144014369366392884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581121) (lf 8191075019440519381000) (lf 1581121) (lf 1581121)) (node (lf 16040878283) (lf 7969741127546529169444) (lf 16040878283) (lf 16040878283)) (lf 3539325)) (node (node (lf 94569074278532) (lf 126456051843126) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 7305577262904345001996) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800631) (lf 1071957878195994672) (lf 8523800631) (lf 8523800631)) (lf 837769590141796363))) (node (node (node (lf 2483134469) (lf 94563771711512) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 9150566961834990714964) (lf 11745452199) (lf 11745452199)) (node (lf 12691760790363645214744) (lf 7969741118750436147220) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3391773)) (node (node (lf 10134659219) (lf 1116987273641361452) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 6124949611188743929864) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304034852) (lf 7305631313796454940698) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3473749)) (node (node (lf 2214846487) (lf 139646433034292) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 7010510420318724866056) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2089199) (lf 909828290805055524) (lf 2089199) (lf 2089199)) (lf 9060401176)) (node (node (lf 1035927981531652230) (lf 1144016568389795898) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13624713357) (lf 8781343810401557757964) (lf 13624713357) (lf 13624713357)) (node (lf 136905775456441) (lf 1071964475802632260) (lf 136905775456441) (lf 136905775456441)) (lf 102260353220619))) (node (node (node (lf 319495) (lf 100061329932312) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 125358956118106) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 8560181044298291658772) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 10000416900) (lf 94563771940908) (lf 10000416900) (lf 10000416900)) (node (lf 12685107373) (lf 8191020976244990836744) (lf 12685107373) (lf 12685107373)) (node (lf 108203214755541699262988326) (lf 8191327230915257237530) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391845)) (node (node (lf 12819095703) (lf 16643981364) (lf 12819095703) (lf 12819095703)) (node (lf 46734143692805) (lf 882806691161735176) (lf 46734143692805) (lf 46734143692805)) (node (lf 1007715) (lf 828755801064947750) (lf 1007715) (lf 1007715)) (lf 954857684640038923)) (node (node (lf 90067113590792198824411146) (lf 9371972912422530613306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 8560027917512914272268) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 8781650087062056714310) (lf 1810621) (lf 1810621)) (lf 1116998270033264704))) (node (node (node (lf 106507) (lf 1144019866924613656) (lf 106507) (lf 106507)) (node (lf 11363716796102272647188) (lf 134702523547656) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 828750302432985110) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 48929945346069) (lf 1116987273641639980) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117047) (lf 8559964864919107715080) (lf 140200686117047) (lf 140200686117047)) (node (lf 1908841) (lf 972878685319921696) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 12013838499) (lf 8412580088802280210486) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8781541966586139164680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 7969885243834116915238) (lf 1728691) (lf 1728691)) (lf 116557561364532)) (node (node (lf 26941055082509) (lf 8486484164185122619456) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 828744804740546580) (lf 119311307530389) (lf 119311307530389)) (lf 3318163) (lf 119856096297046)))) (node (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 15435874376) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 7010501419716539875348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 1433759) (lf 16643981336) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 134704671424600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859747) (lf 882806692101259286) (lf 1859747) (lf 1859747)) (lf 3408201)) (node (node (lf 2214813717) (lf 981886979388424244) (lf 2214813717) (lf 2214813717)) (node (lf 175926222913568) (lf 6493992579054663139336) (lf 175926222913568) (lf 175926222913568)) (node (lf 15973761194) (lf 7453250307880231714852) (lf 15973761194) (lf 15973761194)) (lf 3441023)) (node (node (lf 125355869642884) (lf 9371972910223507357750) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101532535098123517960) (lf 8559955859918876213260) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 17114800375) (lf 8191246178216592326704) (lf 17114800375) (lf 17114800375)) (lf 100061329932299))) (node (node (node (lf 10000343173) (lf 1035922479140667416) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (node (lf 16644776148) (lf 828759098391920660) (lf 16644776148) (lf 16644776148)) (lf 3260711)) (node (node (lf 10403111059) (lf 7822239236948668891180) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 7969624018563054534664) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474179749) (lf 6493992588950267789338) (lf 128108474179749) (lf 128108474179749)) (lf 3408215)) (node (node (lf 4228112411) (lf 1035944469373550644) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7969741112153366380552) (lf 5033730115) (lf 5033730115)) (node (lf 17114718383) (lf 1071957877390688292) (lf 17114718383) (lf 17114718383)) (lf 1138712)) (node (node (lf 7046750245) (lf 8412670162993851039802) (lf 7046750245) (lf 7046750245)) (node (lf 1810573) (lf 828750301761896460) (lf 1810573) (lf 1810573)) (node (lf 1121531563521933496) (lf 1044943977549987910) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 12482723851))) (node (node (node (lf 1368199) (lf 102259413696536) (lf 1368199) (lf 1368199)) (node (lf 3557187603) (lf 126459138850916) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253867210) (lf 8560289130689348747284) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565)) (node (node (lf 47832447000599) (lf 1116987273641525292) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 5903633718300100444168) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 7969732118148251156512) (lf 131407277777095) (lf 131407277777095)) (lf 3359079)) (node (node (lf 4362346527) (lf 1144039658134208564) (lf 4362346527) (lf 4362346527)) (node (lf 15369543875) (lf 999900281473581064) (lf 15369543875) (lf 15369543875)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059)) (lf 981879282806915083)) (node (node (lf 11745468587) (lf 12885491776) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 7969741114352389636108) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529118) (lf 1105992))) (node (node (node (lf 1155211) (lf 126450682888216) (lf 1155211) (lf 1155211)) (node (lf 11437260579116744491030) (lf 1103500665357533196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202699612319) (lf 8560009908611962896406) (lf 140202699612319) (lf 140202699612319)) (lf 3326271)) (node (node (lf 18143619751945) (lf 125355869110316) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 828747002958528520) (lf 105015911309471) (lf 105015911309471)) (node (lf 66527500755017) (lf 7305793446681575456800) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)) (node (node (lf 15235080355) (lf 1026920777310076982) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 8560289124092278980616) (lf 126457193447558) (lf 126457193447558)) (node (lf 958549) (lf 8560262118987189125158) (lf 958549) (lf 958549)) (lf 119856096297012)) (node (node (lf 11068532859376786243596) (lf 139650862661696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237781) (lf 8559964871516177481748) (lf 121510599237781) (lf 121510599237781)) (lf 3514795) (lf 125353386082390))))))
set_option maxRecDepth 524288 in
private def p25463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19de34586768ccb1a2c33246578d16195a324c68b0c911b2e36986ca8d731b4c35c46a38da61a8a31dc6d30c751b8637586e08d431bac35046db8dd61b6a2fcc71b0bf11b7e38d86de8d031a0437446c38d021b0a349c6810d251b4636886e68d9f1b9436745f38e1217ca347c7090d1d174638b85d08e231c542e8470d8e1a174237ac7130ba11bce38885d08ac71bd42b146ed8de6158a2fcc6ed0ac5003e2fc800e8beb17d400745f38be6003a77cc2b5027e08941734e6b816a01547354e9f8b023a7a711c0831c4538760418e1c8987161426141b180be06c20dcc05f037106d602f81b48367017c0d941b780be06da0f5c08303d537ce0418df28b7b160c2de44078b0e101a078c05d01e103ae02e80ea898f161426344c58b0a1312206c587081910262c38408880b161c202440b8b0e102a2dfc5830b7d17062c185c09bd302046f441178102045a08ac0810229046e040811a870301841c04e318b4238c277bc34b1c15378602f8de09deb09040504ef3893a00ba778c2d9041d3bbe0a580ee849b0c64126437f803a00ac1bf438380c20e0a776c14f090d3bae29b85f08cfb1b4433e46af8d021aba76dc0b101e60382742c08102aa028230cc14b0141025630c809480df007c00b806e8c473a14045461780a6025402986170dee188c76d80e09dd31a543024ee780be13941c04615812a1a9c30a43a786820e9a76fc6970d4f1c243534e73845e3b7a34cc0951ce6038a309c0950c26185c38386f70c0a1a64036800306e93b9602f823101413b8e018808a8c37025430d8ee18da21b9c2994edf8106028230ec61d01293b762ee82e89db709ec0d84ed98c260252377c70f0dde158a76bc25306693b560298035072a01b233dc6e50cf53b4e0f682549cd3003c04a8e690be51936368864c9da3012c70c40ed80ba03b2767c05d02b203aa765c05d016e3b2a348c6f70d213b3602e8ecb829603aa34ec6810d393a1674280949d9305d40cb4ec78c2a0252762c253042539c60b98e7083af0ad40eb4e6180be3982761c23306213b0603d81d69d7f191c3804ea78af63a9a75ec247063d3aee170831a9d731c74338c70f0ce13ade2dd844286fb01841a1837c9d6b012c06b4eb3829e059a758c6fd0d0d3abe2d78ead8ba21bec387870c9d571984323c6eb0c8d3a6e0408e9a9d53017405b80ec8bff17fc35c4e6184623982753c58b0b5d3a9638e86c78e1e1b1a751c5910b5e0a040e1831a8dfb1bfc37e4ea18c360252359c70f0d6519be2c0825b04e9180e18d86030cdd3a7e12d82729d3b054c18a4e9b8172046a74cc26105ca0ae238cc71b0e32395274bc57b04b60ae4337871b0df216ba74ac01300e13a362c0825b1d19192e0ec80951cd2192a039c05b00e53a4e0ad80a09d2305c426881aa8c131bdc30440ef80ba03ba747c055012a39cc0734e8d84e6390415c4e8b8e3619ba744c58104e6394c2d7403f807e01c2743c7090c953a1630987070c1d023e03f803d011d17ee34e80950bf61872741c61701293a0637b86989cff0d0420b837a9cfb01040384e7b807e01ba73cc085014139de73980948cb3196404a4e758dee188a739c6230dee185a32cc61909c603822fbc5f70cb1187e383861e9cc7025473186049ce308f402f828b036118c637286309cdf063c5244e6d807a01c2735c13d01c118be384862e8d2b1c1c34a4e698e121852733c0470c7f01fc04746258c4a1b9431f4e658c3e1c1c30246418bee19020cfc641012a17dc30d41998332005c0cf411981020462731c7070c2539860b981b09cbf100406d4e5d80be08f40b981b29cb7162c2f08ded0b5937be00c802d032d010e02180708e171c2c2e8411d81020472187c58b1bdd0c36187809f061919b629d85ec8c0318043364e419c8219ba72cc17d02fe15e22ffc5ff0e05395e086812c9cab162c32f4e339c6619ba729c6fb0cbb1c3c32e4e5184860c6a727c59906e6106a726c5a30b060a9c2e04e318b0638c2725c179005d39260ad84868c07180c34145e38b2e178a723c31d0506391634186678e36199a32fc5c50bc517f632f831d0bfa1a1a721c7191c831c6c32d4e3f84ea38362e88e0d0cbd16c62bd85b09c7b11cc2ec4e3b81be0a0a378c25903520a02362c6f10ac51ad637f86b48c6b1b1438d86349c73167c2f6462d8bfe18b271bc42b16e138d60358b588d631ac438d86c49c671c6c37c4e318a2216f2717c44d0ac61b2437f86f09c5b1ac435ec71b0d7938ae31c8e298dfe197a713c2510141389606f841c9c4708e40f544c18b0a1302710c59705c60a0270fc57f08460f4c1f44e1d82ea08140f54e1b8bae05ac0b2814d0661386605b80d69c2f035c014819a9c2b0b5c1684e1382b2120a708c2d90bb1138e372862489b7136c27185789c1f174436c8e0d8dfe1c420bcc17702f215e2705c06106f938262cf84809c0f16ec2224e05817a0f8a701c14f090538060a581649bff026c0b345c38b06170a6fec5830b3e17026fdc14f02c937e6030834306fd01c602d80709bef174418d870d0e1e1a126fac44b0ba21b1438d870a9be705ec0f54df18af616bc25886fb0daf1c3c36b4def8b5e17846f6c6f91bd71c6c38c4de9818e045a6f3c57b0b2216c26f2c3db07ba00ba6f1c5c904c20b7c15b4de182f608dc0dc4ddf8352073a2d6c57b0b59) (q (ReplayFast.packedGroup 6 0x1e76042808108e23f923bbc7a50046004c06b8099004a06c40388fe100fe02043bb87b901be2fc45618bed03820cbc5fa47778f4a008c00980d71fc201fc04180810eee037c3fe441d8e6a10743cc872b0ed61e7412d82750cc61ae42378e2d0f411dde5f98bed064a2fe239ac7770e52035439a477781a2033c3bb441d883a008c00980d71fc2020c04087350f6a1ddc13082750cb6199c3f487f78b3a037c5f98282883b1f04011801301ae026401281b11fc210743fb4bed97da2e0c0908bee8fef3fac130808301023fb413a865b1c762fcc06f827d0fee04346014bf397e60ad45f64fed81021dfc3bd810d01be2fb271dc2610cce3a2c15c810d0fee167471d4feb84c20204394873904ea043432d8bed18063a2c13e82b8883b0214040847308c6119423b83d10e7e10743fe4e2d87a6109c1f5441d88de167406f842701a2107471683ea9fd30fac13a8fe78cca1aea7f2c3d908c93f8e03f808304293f8604b802301e13f7e03f80811962300c0938baa9fbb004c012819a9d8b01fc0418ec49fb717243694fd9810a020c78b4fd78ce219a27e6c6651f993f5630087049fa703543b74fd18bae0ce27e7c6d70da6155c2584fcd8e0a16ba5e1c12517853f2e11b817b0365399676a8e6501c13f261188fc4830306040c185789f8f01ec10d8ea09f8b05cc0d94fc3865e09527e0c3c9068213441bd4fbf816a1a627dec153058e04527ddc14d01413ee611782011f6f05d40f547198e321be27dacfad014202041684d9b9b360dd27d9cb9b01fa2e0a752cea50899003e357800e850f0aa42e0427f84fe15541434c3b843a088461d4fb188920e8a7d7c04b01b53eb60418fab847202827d4c3af17313e9e05880b517091a6602a86989f4b013c25f819a9f47013c0174fa18b5215e27cfc21b02de07bc0ec4f9d82a202fc0784e77826e39dc0724f9b9c521a1a7ccc2eb04ca0b2a7cbc2e51bce37b432f4f95891a12c206ec0b90229036606e801501b13e4e2b984c09f230f64202434b86960e0a7c7c5130b793e3613b855f09693e2e2de856d09853e262898f4e9f0f096433282728e231ae43884f8588e20f642034f838d661b5c257855d07d13e0623c84529eff0f642054f7d85c20aea7bdc493075a13042a2851c9ef311cc2c58493075a117c28e852908ee177a7bbc25905c60a0a7bac36309893dce3398e290cdd3dc60f28e149edf10947b283ea9edb124c28e4f6b85ba0b327b4c473075a117a7b3c497005d3d9635c87030b613d8e2c585b09ec308e41884f5f86a212ba7aec497092a00ba7adc3d908bd093e12780a09eb30b5c2ec4f5788da11427a0c46b1e813d5629f80a09d633ac418e4f5381aa04c27a1c4251e853d460f2851e9e9f124c2614ead9d5a16b27a6c1e505953d2e16e8f498a6e17b27a3c25b05793d160c681fc9e873ab42d84f4187aa114274ec239058e3a7266ac015032d329e239846485d30ad41744c6f8096066a634cc69027a329a634cc6f18d2051466a4c6f828604fc0a38c6e994f050409f8ca69e7f053c0504f3d8932147279dc21f06323a8433e82e69b3b00d41c483771b373ba40364d999b3636741c98d989b370e241c68d9a9e73007408b4f3782a202fc08a4f3588b637a2799c14304fa0382798c1150232031c22f4f279e4e05aa797c20b0c7d3cb60ab80ea9e570ffc21e4ef3893e3bca794c44709053c9e02280dd08ea161c19646c9869e0d342bc432d865a1762362c6c50d92112a792c0451c313c8e19381669e4301740ab80a09e3f00a406b4f1d86521762722ce4506353c6e00a80709e33124c2604f178a6e148230cc05d0c31184632686110dfd3c560ad830a8417082c2ec42ef85de0282749c2331d253c4e0ad8ef49e2312642914f0f867a0dd2786c15700ba3bd2785c02b1c153c2670b836a9e0f124c2914f0584b60ada781c475080d3c06139865d1dff1a1418d4efd8b06176277dc41701cd3b8e0ad84829d233a441854edb803e065a76cc4750bb13a660a681649d2f05e40ce4e91848217aa746ce0f096939fe0ab80ee9cf70efc2ec4e6b897e066272dc34306d5385e1a483470af11c6e14087178cce196a38ac0b701d519e607c8e6a85473a1c33c429b853615c4151461780be185a311c0770c451c4e2c88e9683af01ec0eb43a780fa0e9a387c0591d211c361e38e7e861f171418747098096385a383c1371db51bfe03b8ee28def172474646eb8b923a62374c04b032d1b9e2e28e5a8bc717142f1406d80a601b2229c5c708a5113e2e3844e8897171c22544b38afa12ca25ac57d0969022e03b808a83b301ec0ec410f80f2043a1bbc05906ed0e9603e83a486eb01641ba437b80b20dea1bcc05906f106ae02b81aa81cf015407340e380aa038a072c05501c9038602a80e0874701f41d142778b0209da13ac58104e909e62c0827887db15fc1f643f18afe0fc21f7c57f07dd0fae2bf83ea84e7160413941db80f6076a2d7c57b0b5d177e2e285de856f172415b44518b8e1142226c5c708990af62e482bc8577172415d42b98b920ae22d9c57b0b650fa62bf83e88bc317142f044b78afa12da257c57d095d12c62be84b08dcb017473d46c58dfe1b12335c6ff0cd51b6637f86d88da71c3c38646518e1e194231bc70f0c6d17d637b85f48d4b1c1c76c468b8e0e1a92344c68b0d11) (ReplayFast.packedGroup 6 0x16c5be84d116e11c9e64b87310f061fe43f187270b7a017c02d8b3f0022007c2a58cac8e4f1c9c0de81c10b7a004400f854b0a26066c69647279f1e1c9a3c1cc970fc61cc47c787db013605a4398805b0022007c0cd87830ff220440de81bf03762dec2a58b5099470b74152481180ba016c6448b2b01f2337a3c1c011003e066c6518d790f06063c4084ca380be017402d8b3f192a03e467447db992e1f8c3ed873100be017402d8011003e16f465187f9167e3254289819b0e4e345c07c8ce9065e071c6ae47278e4e017c008801f03361d040c78d169af3017c02e805b163603f46404ca399461fe639d87f908561f7a3f1c09b0fc5328e64b87310136016c008801f1946121c2cf90050b7a32b65a881bb200e2caa651cc970e62160c04d8011003e120c6518e3d05b2065a651c09b090e40140e081bd1a59325e3988c970ff22dcc02f8d7d038a07046ed854b1b45325e39887f91946325a64ec68f06b1325e5b9805d00be325c0e281c1195a152c64e4ca38ff2104c3988b7300be01846bc81c5038237542a58d9e96e7018402e805b16f22bd42098b728fb71cc402d8ddd16be1cc46ee805d00c237146de8ca3071a104c3ed4ddd813617043f1c59f090d1cc604d8731090e1f8a67ccbf719f22b3402e805b1baf03cc5744cf980ba2fdc02d8b0c97ef33e407c80ff17ed33e660980f518ed2b5e00e801101b51f8e39d8cf90b7600740088d830fc6035c56b47e380be01743f18dd7192d33e639d805d1b06377465180f919f1377602d8b5e8fc703e43f14ad780ba016c57a8ad7162d375e02e81c519592b5e0798ad69b07026c0b24d819bae36046bc84cb1b05375e6ee8dd5099a375a6eec4cf09a23772810c5a30b7d407e16b84690bb1407617185e320370c6c806c6890e412d4e0dd8b528f9f0d8c21e47318e6216ec3e79005194314dc2a647cf99421f3c0b0873a99d7070c58f4ca1813605a42cf873b00c2017c02d87df00d62c4c5858b19099e142440b901110211f8e02f805b19d62c5c0e28d0c8e87312456581c518591cc621e859f0b7e160c04d801d0022144428985450a9611d42f5848320120f643988f8d01ae045420583af08c91cc6398809b02d21d0c3f18ca10ff11f8e02d87e3202e134480a8b6299431d0c1b988168e87018402e805b19422d6407c8cf48e631d0c3988737202e0dcc80650198e861cc41b98736a02f017c02d8b351ab2071c6885015838206f4691501380c2017c29d84f2a023018402f900f892213c2806c06100b62d640de8d34a017018402d8b591b1f07046c750098022007c0cd50078a26066a802c5490a9638e42cf83230b7d400e03880170361391e09e813f1c8d400616b82cc9fff05440754ffd80320084013802d1bca1022292c4990a493fee2728fc49ff3169c2f64ff78442029c741445b88b604727face5903613fce1d2852f0da21ab276ec449021d051e0a3822d1db9039e09e80b501cd3fc602a81451d411e2e11181aa84930164268807d02e209240ecc1d90c9e1a04297424984921e2c2974fe986d2012c2624f9985aa3e62443cfe9019e03544434fe99092034449e4e2f8df61b5c257463588da171c130810d1c5d04be31a812e9f1b0b542ec46bb8a7616942f546b78b1a16b21f6c3550d6e0fb42ae8561096a2fb413a46b78d6e1aec36d86651f19154e2a985551fd13fbe2d382f70bdd3fb60a68fac9fd7162c2d64f8386aa3e0a7f2c3ad07853c4624981df0a3d3b16293818d048e07fa71dc2e30639383604280831e2136de6db8b63071237023bbc5810eed333e59a8d63071235923e0c6dd0c92073a3b0c7f703eb07d43e04467810a020c3b041f583ea119c40f4c6785ba19b62d2866c97c307dc5f047a5831a12da233c4670ff91cfe2d085be88cf119c3d2841d1fc2020439f80df18ce04344054c718a8a17aa3d0c0250361119e20e879d08ce16fc239808500fe009c009851306d60f0a233c097010a02042b7859f090e119a0fac1f50f491c960c8827683eb3f8420e87250f421e74405857b013201fc0418025010211b408682610b92333c5d78c6703ea174433b82b904fa06c466447a18e4a15ec2e4808501061fbc2378f07102a149c2e886650f421e1a602c6ed0d720fa23d0c1911d3d1d862b685228be3120c2f847518a5217823a6c5350a991c967f087510e4a1d323aecc13180a04845c847258ea210747f0879d0ec20204392810d18ce037c3ae47598df61974337474d8e9a1c9413080230026020c040875901b6034c13a865b0cce1e843ae4c6584ea199438285b098c701fc0098083004a066c10a4bf980fe020c1094bf389622fb636d86608fef0b6476247e984b2033c13a47b984b209d23c5c6d11d411dfe606812117111dee2bd82e5061d1dde7068e9e8ee716142ec441d883a0ab23b5c6fb0cba3a7a39cc18b031a1e2a395c3d507d5107604c802503623f8420e87770e721cac067876a8e731e74011801301ae01c404b87730e521cb439c810d0f721dec3bf81651fbd1ee60098071004a02046328add035206f40e2874518c631c4287819a8eff09f40de86f68ef701fc0408afd156609f40938b01064a2be23b9c79d019e1dbc3bf810d0ee6037c3bd477381022b7403587728f4309843fb4777883a1e74011801301ae026401281b11fc21e943bb8feb0e59))) (q (ReplayFast.packedGroup 6 0x1f41e28341013a18847998dab034633ec383813715b6069c74141a381363c8a04ec05d194a017c6b6809d00a217cc35181a50346362432c8201026e050c12a8cfb064e36aa173c145082e038a105cd630a9607046c640e1828a0382103cd83040e007c030880319ea2bbc67782e700c22a1c1df820a85cf01845e0805d18f602c402f8ce7019640cc04e809b003a32dc08a82b3168e33f40a1822904fa3ccc31381bd0cfa3374173831704aa07b4100861119d92d1e00e809b022a0acc04e806106463ef46768ed30c23017c0308ce702e2088c05186111d812bbe103880300c2017c0e08ce695db049c00f4ad38136007400890450c7d29f681885d89007081c00f809b00c200744018ad314fa17642398117196d2b6e73a80b10e0e06942fa4a7d80c2049c53e4ad380c20ef41df85d90b0e160c5508393158b10ec5534803840e007c030805f10062b14569854b00c207040938be6958b200c00f806100be2b14569c12717b92b161038061201607040de81c5158a36841048d4a958b175c2ea806115a62b146944803840e200c00f4ad7837a34a2569c0111db52b1604e8f1d04a9200e008863f023e026c030805f003a083416b8115198606f466547f983762d32351c07b02e217ca160c09b003a0b0408a4207840e007a34bc4c109e715cc205439b86c62b12124c5ad0d460e6a103c06100b601745778d83162603cc39d401f80c2016c27987f9003e1a5c1038ad300c2017c02e805b1d6e092459c8aed16de105c26781c316961524277880284933adc02d801d00220e1c06b8ad8840f1a5c00f84f300c2017c02e805b00a229dc5ac8b3515d22d5c1e58c15028a105c19e85450a963e3c6db8b4909a20dec34e8ad715720efc1d985d916b641041248207168d2b5e03b821d014e1872569d02715a11a5e030805f0d2e413456983950d2e01848138bf118ad022e0fb808a95a71a5c00f8061204e314a562c49109811a5e34b838f0712007c3fc805d158a2b4c07c8eb719512b4e75b8d831a012b1602e8c9f1b0640e234bc4f3003e0e2434b8a83882e1cda34bc05d204e2fea00fc7f9003a004472f805b1506312c1a884f300ba1a5c20b8ac3071e007c5ff469789e62a0c6258351158a0e3c00f86968417027478e820b04a91a5e56283cb00be30e41d78c5906821a5c7e08c308d2f1a5c565c6a707492b1602d83cb0136017c02e8051003a2b0c564903f075e0ef40a28ad3155e0d045658ad9099e1c3434b86a70746111c224811715892b2e02d805f159201442a2854b15b62b2c7e08e811fed2a0e3fc84f308ee2b5c1d7843d07760fd422f83bd1e72360c54150518cca09e2827cc5516b20e4c6d64c55871a0e145ab4c438b1e16c23fccc4318aa1fe41c6904f204e0704623504f80be409c61b4c4380c2017c621904da04e30ca621cc5500c241348138c42a09b07043fc4dcd8b5e394c13a47f9a04e1fe25b5c38b07222daa3fcc05b0ff22b5262ac06100b6409c62a8ad115aa0e2c2a58ad898ab409c62a838f071a152c62e4c5580c231541cb854b18ad372e8268dcb072e3732826c393072a374a6e7c389071e0e346e7504b8a4e064413c904997da12da823c7191d4d411616b8114a0872dd41c28b6ea083004431f4c618b3e16f262fcfcd0f71312e01080110b0e16141b5472b88d61caa279d02709e52b5e2008ad6982b2d841c38b56980f1bec32e87b889e713cc030805b20822b42541c061102f301c60a8121172d13ce02f8c4b071e2a0c61c8c5f09e6205c2688c3198623182541cc4b07122a0c00f504180d61cea625c05b0e4e1fe4625503f80ee01f455783b715a540f62d685f90df140ee209873698df17fc2d64c4b88862b52624c69b1d02138c741800501c53116330864703a1310624884c296a72d4c5a146a38d461c0a61dc6a70c7930d625f8c6e986315240e08c489857197413c44f38136404c24344ef89e615b42774bf18a9607046214a83804200442c3858506d62a0a00fc54b0a8a017c00f8c310382310200fc54b075e0ef41dd85d91856311404d805f00ba014400e8c2d17e230d45c580ab18760f14018801f03da0b64311811502ce04f409b8cb0803f027400f81eb0a4130ae04d805f00ba014416a8167188a303c6168bf1186a2e2c054813718760f140188623024207c460182c51855311662281c11895311681d81c1188940ee268822b079a0d047f9503981f233ca81bd037072a0e246df50379b5a0e3c6da5017a02a405a805c06100be35940e2900b0a9636fa804c4bf201132de81b8cb7024a2f0281bc127023e2ec281ac5610aaa106a819c06100ba31ec07a8c14a06311cc79c502f8b16177a816c3ad0a39404e2d29012a0573b7c1d1502987ea10ea7dfc13d1f7d3ce604d8f388e63017c02d8b3f00a22df4398822b0c35409e00e801101ad409637d90238cba09ca57cc18f1d3d1d663ac85b2956b2acc5638aaf02422b12559cab3156a049457c4ab3824e047c55950078322149c25b50058e4e110a7c7c22b043a2d8c2a38b489e0317f43374ddd80d6140c1b98b749b3f167c2df47a58a4e1e926cec3d31c9d0ce616c8253067133e602e805b19f135e62d182a70b7d344e06983f0995b0f4c1f44c9784b23c02640c4131901204619e8d9c8fc7344c0e38d5a8fb706ec0de8b508f072fb4139473180c2) (q (ReplayFast.packedGroup 6 0x14342614e5f831e3e5272bc4f90b5d156633186650d7217442ac83ee9c830c042d385ee96532ca41f74c7b8a2231ea53bca770bdd38be13282ff05951f7e1658153022d004600887de9c1f383c2584e2d84b24092715c66f04ea09644b64dff82c2226a6f9ca1d1b9f10d444d4dcb82c236226e1c2d91df936de05c80d69b3715ec2be895c9b2b0ebc2024d8d88ea161c7ac4d8985c62fea6c1c10d1e8d33f6065827499f7096413b4cf98b2e0b8c2f04cef8056006406d4ced9c823c12673c2e11d4e38cc7824be797ce1c7a665ce430bc1330e0a880bf022d32e62d88b478df619743598b46995315841f54ca5a04a16ca64fc5fd0f712f762e28bdc9933143c2488c7a8e231c441f74c918b762c3263dc5a109d531e632d827298eb30ac37d46b187aa3d0435883e898d711e45254c598b0a069260ac3d31829315e00c819a98ab3d1c7208e9e98a71c642d84c4b86e6134a618c5130985305606a858f1edd301e6038de697f73ac46f34bf186ce2fae0ca84c497cf1bf47534bdd8da61bec7534bc3943a2f0627f8a5e976b015473b4ba785c21bda5d2c0d517470fc45b9cfe704f12dbe2cf85ee82cf05240b34b4f9d7217825a5c01d01412d1e1f58b298ac209d248bc58b0b22245a54fc2ab153d2bbe1e48ff28e27165c7cb441f8b921c4a00fc4f9003d0ba611282e88117163c20f405b80fe016a01bc03701152bb66e78dca8283050476e4ae988e63f9256dc2331f751d261eb8f8083af08940eb43a7878a0e9a387c2270e1d1c3602c870c861f15ec187417d82fa1d222efc1550bbd0b060aa82c095af02fc7ff4ad385c6178a37fc0a30dfd116e0aa845a840f13741034abf82aa3cd255cc2371be52a1e03c807b1e8d2a1611d80a095072a0c59481c11a552a0e0dd81bd169d29f6715827494ef15c41654a73832207f2401c17303611ffe0698e2c8fe70bdc7fc47e389fa06342938f948f1b08c40db478b89fa063429381d11f2a1b5c3224613805200540cd40018c2600040038d9a8e930a240da474782e606d23a0c57509e11cee0b8878a883f10941e9841e8347068c5e18cb88e6f16a424884ea88b7031c22d405b80b63bd2398c3d908c11c8e0aa80dc8e0f11b472b46a38af2385c24d802e862b0c5418982d505a1189e26f83828c231f8c0e08ad68bbf11742424419893a0eac28e437182e606e2193c1e5041d081e2b685670ae6396404ec23103650186024863e80bb109c2168a3e803f16342468e2f0b5d004602e805b0022081c030801f013a360c56f409d87120c9c02e8d83077631e200fc0610022081c00f8389013a0dc42ec805d08e63ce41dd8ba5024231aa1b8c3bf064f0e2404e85d8803f007c008805d00b61064008806100b601745398e7a80c30044103801f00ba016c6c1832707122b7c030805b00ba106456f43279b06017402d8011040e007c193837115bd10660938ab086e3016c008805d003e2bb40308ab0864f0e3c02e8d83064e0dc463f854b201231d40e38c7286e301741de838f06e2049c5d3437180ba0ef402f854b20120dc40de81c719190dc602e812717450c9e02e805f192232a42a581c11931027602e8c4b15090186569811f15b9004600f801101ea0182028c47508150046008809d003e0144103806101e6110c02d85bb1b0610641c38b1080c3027410383270885004604e80511d6e0042010c46b07aa0fa2008c09d00a2081c00f837100c203d400885df08850046010801106d6184480885b90881184602f805b083218442678d83161518463f980d30f19177e393841706c61ffc284841980b6360c58c4061840e0c9c0304371813a110c00f80f3040e0c9e541872680c302743a38441013a1084103806100be1cdc1b19019082e10643a084ef0a0a14a42d686f91bd6177c80987488583117408b421d826e02b434c420b8b0e069e2c1843a834b0ec42ec41a3824e047c5da409d813a007c07a873a813b007c04e820701ee40ea04ec207013a068c1b887368347027402d801f1b061c8c58a820703462dec1c38b6d077a049c55f41a3826e017c02d8b3f0162026c2a58b51043a02b434c841716e6151424385db0e61027602d801f01e6360c58a4051803e032c0288d8319f1014604e81a300a2189c31486d10d3a081c02d8b57067a305402e8ae900be2cd404d80610a8a3e3c6db83cd09a214cc1bd85db082e121c5af405180b602740d3805f166a0174574801f01623ccc5aa8a770136069455c8051076217641908166834b0efc0d241a780b6027410381a318aa2d7400f805d15d202c4586813701c6105c80241a58bb20c846ff4051840e016c04e8b5b078a01f40d18b57067a305402e8ae900be2cd453b8051010e2b2c1e185d71f1e152c53e8b4915fe029c09e8ec68347007c02d805d013a2ba4058805f166a29dc10383af07762d6c1e283411596188479981a316aa04f457f82c10bb1068e04e805b003e017c59a805d15d229dc1de8ab9040e0ebc0938b0d01623ccc0718b550826105c5ae8b5f0e4e380c21d83d9194e0b0471e409d840e01841c7809d0146068c81b83bd17d5068e04e80ab0146081c1c4854b1b1a0ef45f2409d840e0e24030805f013a082c81b409d813a152c8049016813b081c1c7809d075e370a04ec207071e007c02f8d6d038236540de8d3d00ba3294058803300a2) (ReplayFast.packedGroup 6 0x24ec010894a97ef0b846658e9e961b2fdc5868dd71599371e12d912094ab0dcc52a49cb8b8e17244e54d8786c641526c2c5350a3d34860ea91049a3b020404182d097c336145f08d1c97d3056c1664be38562371a5e9c1f71b0e2fa40f98d2c83ef2f4c0f781f717c52f4e5e981f11a41448617082b8a23f026412a511d890e118a88dc22f046a147a88cc4931cee14d47dc851ea1db124c26190ed222f013c26051158a1a1d32889ca0b085e140450f50a1813e09520bbc57502ee4282888cbfd21a933560148cd498fb26cc21789bc97fb31f460b8ad501f22ff233fc1a9147914c629886810cfd001600286a4a21f02c4071510d84a6085a63ed10b15e603fc63e510b81e603d458a507da0fa264a796c2a11e5a0a72884d05f14b517f62fe8272a20f2d746c881c11ad14416294851ea20708f40d95101813e121a7bbc5971eed43fe170831ca1fb124c7b6852302ea43ba819cb791b4607046be4a47870e2dc251bd033148e28da87dc5a921c615e287cc2e112c54346019806c9457140451550bf831642fa5a4cb4921a143de0c590f5848e07e2879c18b1d3d43c615080c30af143be291853903d543b624985231d92130a875c02111f5438e13390ea80bb23b402e4b49a1c62d22875c269005d43a657b841716e9439e11f81b29bdb162c6f64d939ad62d7c0e08d92a1cb35a469c81bd16b9438e0e381bb166943861eb84791c9d436e86d85e0a1bf11dc2f350dd94d2436686c8a40a1b733e4170896a969f270474f894292cf0b845a782ba90eb0b84171896690db21b443a50d9885e288a433c2df10cd435e51784791469435644c901588f222425a4cd59202a2d22000c0590001434e4dc84791375422e335871ea0a702ec05e8578a093030c152502f84d20a72755ce9f05c233b2721c25b04b225aa710c76b1d4d2f9e7218cf893df06a471049e58b5e3a9c82949618b5e3a9c4b048f79d5609ca2f3cbe7205d0bbe2f3857885db0bb417748ef91de2364215883890eb21d44f2486d93c610944f1843310d90176845805c90eb27bc213887491db239c217842511ad237e47688df11ed276e8248272896b064425a865303f521a64ed897101be21a2834c19120d143465908d110382348a712c4791c49433e85d866ca19b0b8c18d4e2587ae3892865c2a90b7d42ae85581fea1931f8c8558ec4a18f0c0c29f85ec91c70f54471503387aa40ca83dc30320f60b2a832d0650961431623c88f09ed711e47b550c386ba102a860c56108991b6629386d89ed71bec37c86c71bd63dac2264c538b16314a36cc57d03221bcc25ac6d91c5209e413980cb0abe12d42054c7781be31da85fc06b164142f63288684a17714ec35d90b99d261532367c5a10a2216fa23dc0950d9e11ea752c59507ae11e4752865ea16f10f463050b58552367a859c1912163063c45c50af848e07ea64dc0f5193512d61a884b4a15b2b4c721ce431db942ae32b86dca1533e6c13a50a783521352852c6c90705036e02280daa14708fc7fa50a18982013c0cb509ba136283c213887a9bdb16c46f685e09bbf091c6ef509f886224c22f8c23b0be1427606180eca137108c2188890a13310f42e1509785160b2a637c58f18de387a7a1c58f1e853e862c284911f41282e280850b141525862c68960a12b091c18d509392ae4246498842f1275423e4c2842f12f91ac623586b0946709b4165405d91160174519508da11a3e04845508d945e28fc2148a06a11728842118a4ca113034c62750878b1616442c689a0a10b16442c78910a107211c2168944a103020404182cea0ff41fc2168435141d41fe43d8429112109b6135826d005d38fe2c08e3ea0fb0f5c4c5507b847617b283cc2f10bdd33f61e8856119f941de12b8272a0eb15bc1fa85bca037406c2f05073831609ca838c479205d41be70584f099fb33f4205506d84ca0c04166506b83163b72834cea720cf37c437d855f204541962aa87829d83149c760506387ae112a64fc0cf02c2327a29ec5110a7a13bc830c2310a993b060c88ec0a0bf11e4526505d88da296a805c265201602e4168505b88da252a82cc58708ea3e32756c57b1d59415e2ba82ca94fb09640678a7d02614156248850d0981414e2c68a66a0a33bdc277504d885223c2822c6fb019e18dc096504188e20f6481fc04f0096102a7b5ce5502163daa760c5811d8137de1238df6a07728ec3f188e691c70f5c471503988da28d281bc26505a5325e1718c96a0670f5c51950318a4e1b4a523c3d3148d409e06983eaa04b1b643435019809e0daa80bc479149140462aa8272a01709941688e2f022d213e068884ea01315942b384eaa00b168c153829c89a70dcc27f842909a513660d484d889a7134c2d84fff8dbe1be246fc42311bd134e38086e109a53fde12c859b0bf13fce2c689149fcb10f47184fc18a16281a7b3c4c709860d9c7b34fbd885228ba728c2dd1ca13e5e2898f8f8b463e1e21e85bc9f0310942178a0e9edf0644716ce2d1bcd32a671486b5195209da255c27904ea15842aa83ef095616ba79cc5831f193cd60b088469e6706344554f238b3e17aa77ac59b0afa13e47574e578b1a395a76ec25904e53b6e82885d09da7061c73b4ec19f0e174275cc2d504ca0bac1664e7b97da09da65cc5531971327e1718c9e9ca7394c2d64e778922)))) (q (q (ReplayFast.packedGroup 6 0x6cc12a8ceb163503c60048abd012e008c00980251fb206e426787a90e8a03c40cd829301be06fc57041b9813200940dc8097010602045988afd011215d418a8b37105e0b4c15a87af0f320b8c3e64293899e20120a0c08115fa04f40428b3d06820f1420b844908fa468c3664089810a020c29140098132025c041808122c2002404485710b520c52044c4990012026401284f709e20a4c27b84f10012458458185bf103d00268b08abd00b2021403f8075010602043c887951fc21c343d58c690f922b745588ae515ea2bc422483cb06820e8c11282b50d5a1aac357864d0c6218740a080890012075a3e4c7950f920204583807f1582025c417816902422c5a3e4c4170ff91c36264808501022d9458087ab15d61c345b347ab812e121a386c341078a1124815870c8f2b0204041903709ee35e43d587950f921f1428487b08f93004c012819b0106020417087d30f921dc23cac013004a066c041808110521f343ca87c9831e1f5a3d5c07f1576025c011801302c62c3c09380d7159d1e463d58081010640dc3e48825002600948e587908f571eac155882f859e1d823d5d161105e1e4441280130106009404087ab206e1f248e5c19b031e2c8c3ebcafb056a2c723d5c825002600943d591cb0fae0b3c3e4819b05ca063c59151cb85c62d52167c08301020b54167516189ee169424c9160957b2af440f4b038132025c041808105160c5255ec081160601fc55e809709ee472c6bc816302422c4a8e5c099004a06c459d80132395473627e8824a39706fc0cd8b26988b311413b4c758a0e063c63a8ea684df00b4015826ea32b12448ca44f388ea0d8c27951c988de26f28e3c02b07be45d6653917508bd080e16b820304660b440a980a0a38b173c8e1c507231d26ee236846f1375470623689f2a37f020c0428f0697d70da45f5425f892e064c7ba40cd84be033413a42079f96081c28f51bd8406023a420c84110ab035442a5023a046157c25951bb88ba380a544c54b151146e62c185872119327664e86069f9b16447e68edca36f254c0c688b2a36b063c0c588fea367157c13951b1a322239a8d7c6010dc51b0634a86c09dd33ba48a751918a4e46428d6c1e51f3146ae06a8a06a353050c88751a78b223ac246fc5830b0e424c2c288df032229828d2c42f147510ce219889c908b211406a8882a3471a9c1d150d5a1aa22828d0c18f1c41429e2cd90a6a33b14dc8ce519f8a2646768c1854ca337459c8ccc78d0a99465e24c85410a3d46560bd84f4a1e30a74150815721e203aa8c9cca70e46117a8c8c19120cd0a4e14981b0a19f1444867518f831e419a8c6c5410fe5462e23a836308093f5617285910a0244fc7ea8ea697d305545f444ed8b4a1504276513f835244fa5a9d18b16a62cba8c5d18b038206f4697518b9a32071c6af51899a32070459750698b16149c834518787b245a28c2c58708e217628c1cf231d2638e26c2c5d7042532d60268404856f0b9413082b68583079416782cb0aea03141608522977f12646c24a03940632d45df51818a6a3cf2542c0831509280e0938bbe935b049c08f8baa92f3280c4d682e512f145fe2cd81a92269180e6f182df0c05403623a840c9fa7403471d4c178afe11bc3694c0398062e2a3dacfd30f69303e705801900e1302e5cd8c0b0242305a601cc030242303a5dfcbbf023e2eba65ac125196925760c5818d12b91e863d080a0991345fc0828c88a2ff2cac07d8ae0a2fb0e34694517b836e06cc1488e58a2f32cbc1c68d4a81c702d407141eba0a6035a0c0c18103d531b60c08e22960b45e458280f918d900c6018806ca2f3041407d8adca2ef098415c517582aa04528b9c15901dd457e027802f06c2457a5d6c07b00f22eb273dce7b200d45c6248850f098505ee0bd8237036145be8a981b70186027c078516d836e027c0774f1b9e3603b28b5c9ff02c222828b4c3ad194d459e11f81b6a0cf419c832c55120c9419e83385aea2cb03548b1c46f1971310e2ff8c42a2c314ec275515f809e06728aec1af032d456e24c84eca2b30bd419b51578cca3a7a76bc2d91dad45560a480810141454e72c81b4a2a305f41c190a5005a0a440da514f878a0d041ba418383d6060c28e43218642176277dc1451df52fd607f80f917e94536249851ea29714dc28f473188e21cc2644c0f9191145262d58442a28f12647a8514588e611828a1c0d50f71450612d82b8a27f098414043f188de0fc289ec0f501e62c6289dc5c904b617e289cc65d0b92096c2fc86d308d233f289bcb3509a22d6289ac26105be0a02899c5371ed944c6129854c9e9b0b5c7a644f389e61312897c4e921cd0ba609f82e8a07303cc897432788de40e202dc15b00b5029e16b8326806f029c01b49cb8b8a272a7c8c4711f21366e2c08d9a9d4715ec751465980aa1962723c1351c8d3cee09c8f3a98930154624512f826e443a7dfc0791f7d40c62be90309f9f15f47e7512d8b3e17ac1208b6ea1731aec29d866d0a1a42e2895c0d50cdd3ac675885ae98cb033c6325129846a3cfa854c2fb05f202827f5d0a921fd1c6638c8feaa24f147c55c84f4a24b01fc04283c296db02040428464948f2bb45b68a4716f5448e2b785710191448624a836109814416170891890a30b844284dd7892e064c2614d7f9a9e2dec0de8d7e9997) (q (ReplayFast.packedGroup 6 0x2e3c5c885471742026c5cb84e522a1026e099822d079a026c20b8b9d02aa2e147d380790cb1026e6248bb500f600160038b8d06f613247e5400380022e7c55780a9013e05cc7fd8fc5172e13242708ba1079a20447d28b9480032abc0548b930266027c0028ba10136072c5c488031f9213a413d84c9172e0e3c0008b9d02aa2e147d386791cca18a42718b950d3a182c036800306ee0f147d4409b81362aba002caaf000a026e0e68b8e800b2abc0548617170a05545ce83cf12de2e4c099809f0136025c0298a7b03962e245c88173100600047e4827b05220a245cb84e70af2031c4168b951daa3994002860489d3027c2748fc4800302a4099838f082e0f2c000822d043e2e842a48b8e8c2f25bc5578815172e0f344bc8616902b2abc40a897982e625e240ac96f155e185c1e488148c2f02d403c8133013e185a4b7caaf044e08b41108b8d17262e3c4b7897983962e224bbc27b036125be73082ff1f7122360388aae904b20945c64877836200a4076429580be0a542bc8e17018637941f1484f909e2e3a433c4c9046e2e341188b8f047e2e8402a82191f8e1b44299885b813e176c2ee84871739039e0d5862501cd214e5cc834b172d21462a58b9e909f151c5cf483580f6089474146c98d92382a416ce171f4520ae5c8828f170520a61478b9083b3089c0ec482582f6208e1458b90903f06ec0e088051711205e2a28b9e902b3bdc5cc48059cfa2aba3fece7d17111f767b991408faf3e047de475d94061d723eac97913b20b7c4d047d3933e280416f89d68f9b1f344bb82e513551f3617182e112d91f264bc82e305c225ba3e3c77110ce21da3b8c77110b51f166f3899e8f6325d417289a88f5f03f4081810517dd1dfe16b877e8f571dbc44647a98f52033c06888ac8f5320d406a88308f4300b41c147998b062a7a3cac53522b51e4634c8c490f1f002c1ba41bf837e34f46b681bd16c106fe3c781c5037e2c823c7cd1103962cd23bfce1502a60b2a08cc15508aa04623b8c85110a51dbe06a884e8ecf05dc0cc474380e607223a0c2e105c625aa39cc48506220282399c7330b7a1d0421e46ab86563aca167c743059e2b640e08c38859f0b3c0e18ac883932d4c0e486ab0e722d4c0e486ab163d1d9617190f88e8b271c4c882df13e11d063668487090205548c347338d9a1cca0e4cb530392072c0df8b328e73070c58d473787ae106a39ad11b0a721532399c56f1c121cbe243815522d11ca60b0831e8e4f24c433789b28d9b3f6429b919d1e4611dc39344ab81aa12aa2fdc3d3084a0faa0d1c1a3181517a623787ee8013002404191bf177e205427c881a8a4b11d41b1912488cf3f4c5694311812e0214040911c859f07140e68c2c8013009c705800885270b5468e419d810a020c29240998ae215d4275401b84b63faa004c009012e01fc011801301060094040881f003606740e28467059e2fe410a819b02c6035c04c82930e6a300a149c1c5033a168c27b801b08ce0b3c5fc809702c6004c01180d7004a020c03f8215033602647ef85e9201e0c44040879d037204341c787dc8133026401284f7052606ca167c19d0036026412a81cb039a014c042807f00ea004c04180250102065c1678d231a5632fc6948bc91a3606cc147828b078a0d041c780a30992320c6928377027a08942fd4467839607340ce85a3003602640098083004a020427b85bf08ce1b3412a8197059e32fc68d828b056a3492366c5a309ee16fc0e681c5012e01fc01180130102035c0b186cd04121cbc399872902c230445de812519651cce0e680130046035c03f808103720e3c3998161019e3042397c09702c6004c01180d700fe02043b8872f019e300c608828f17e91b3604b81630026008c06b81cb00fe020436687710e5e033c396c77f18011b36009802301ae072c03f80810d9a1ca40b0870d977232bc0928c0c8d9b072c009802301ae01fc04081b9071e1ccc0b080cf1819119e0e581cd012e008c009846706161ebc3b7872d01ae058c0b080cf182208246064467813200941678e0d03650c5604b879d090506760ce801b05510b3e04c8013004a0954366419d89ee119c2df401b89ee35e43b0801b012e026427b8d790f42004c041802501020b3c17883150ae216fc191819d0d9b065c355c1c5039a072c687463187ae11322f4c2651a3911f62678b7686231f1c28187b08617020c04082651c290a8e0928bba8527152439b41b9996e205a0cec07f01060672004d1bf0011067616b82128283026404b81f5061503c62b8874080133a54041808101e206740048301206d00260ce80f100122af40dc91cd0996133c2ed827b013201fc0098083004a020427b8d9f0366066c58d8b3115fa2adc5a2816f03e6050459b82e90546075a0a0c5db051a17a45718141168106e604c80130106009404084f7104620ac3e38d790faa06cc0cd878f031e3a7c57d8b1d1636197415a81c31dfd067607880090132025c27b819d037220ac41687c71af20c443ea82e10132004c01281b303362cdc0df8b22837306740788009157a13dc26784fd0132025c012882510521f146bc83110fa60b840d98b36833b03c40048abd0132004c04180250102099470a819d0372133c27e87650e7206cc58d41b980260094041808104ca38540ce8f990132208c3c787670322) (ReplayFast.packedGroup 6 0xc5cc83af172a0cf4000400397422e3403d8341000313241e6800700e62abc02980030002071c5c48fa5172a0e241bb8e8101d63a0c0a18b8280bf017c057800700e62abc029800114f639e45cc807d01822e5c1e28341039a071c5cf881717122e445d08fc51ce2200c14782890522088426484dd17262e0c2bc81431d063a041bb838d07122e6c5ca85bb2051030602f80010142009c0048b9f09ca0e0a057cb8f10a200240398aaf000207140eb409d9cb206ca04dc2211d0502567738b9680cf0f34110800700ce2e3403d801d17360e34738874717260a3c5c18fb30826050c3c840679f96007640f8b8a801b0d2c1c1834f0a39002e24984c4800b0d0c313400394f63c2c5cb800d170a03140638003079a0f2c1e28ba1173a2e6428b85790bca177a001c095171600145ce8f0b172e0004001800704022e3c1bd8235045e120c5d08b8d09a21cec61d80668007000c5c18005173a00345c2801d0046002c09b8143170e2e4c79f8eed05f2059a005c0951716002c5c982010466207c5c7400b80062e0c04a8b8b04fa002c0028b9d001a2e1400e8e848017026c5c7809500162e2a04dc09517163c2c5cb8003170601540e58235045e2e845c684d100f6067c39d4095800a2e741008237171a01ec0e58231171e001c0018b8300aa08f45c981430c3a1abc03380010905019e0068b851e162e5c223845d074e2e62002c0671716001411e8200800b2e4c7858b97015e000c5c180951df618a434e8e7500ce2e2c0a2841700aa072c04d8e8f106a001204dc007171e08c4100409580ce2e2c0618b8f000e09ec0018b83028a00a40da88670361019e0058b8f1e162e5c0338ba109a208047858b9700062e0c057822f04662e345c9827d03b63bea033c00b012a2e3a005c01500150036033800d1742025600e802300020542033cb8f0402001c0068ba101362e2c0018b83027a3c2c5cb80af0002090411d8b93171a09f415a806709ce043c1e58447173a150c244400d81362e2c0018b83040202745c78007027e0034557827d012a2e4a04ec2011e162e5c04d8b8b00062e0c09e80af000208bc1198b8d172605c415a827d01ce1c3c5ce863d0c5e3ca4087400d9e162e5c1e68003170604f40e5807900aa187434e8ea10c82026c5c584d1015e19640d5800d02da0ddc5c4806b1009026e014809b0182001c04e8b8e8183026c064802905d208dc11e8231171a2e4c5c780c109cd0ba604d837881933c2c5cb801d004600041e68ba1047e028204dc029013608f441181b0813703245cf82e9000e026a174cb9301922e7c26e84e106fe3c2c5cb8ba1079a000c5c1813d00f201540e5801d00460004750867d05d20282273c003170601e409e81cb00aa3a8433e82b51df23cec18b816b170d0ba611b8b8d10b60ba21bfc27b02f6147a064c0031e16042c27b80c9047e0802064d123013213ac2b980c8812b08cc04a437b80062e0c00e802300023a4c5c98ee504fa2e2a0edc6250e75075e7728b8a818708c40148976818309ec0da40678c6619f4326817104fa075c1238ef8800708040018ba1047e2e2c00a8235171e002e0e0888c8007080406180c114f60dec5c782311716002c0398aaf038a2e7c00184db172d002e0ed820106f62e3c1188b8b00ae02fc5c28233172608bc5c682b501820b4c00580790396139c763837f172e13440398aaf00ce21920edc0bf170a08041bd8b8f04662e4c1178b8d056a08c45c5817103963a1c0ed437b903e2e2c5c8828f06f504fe0dd87fc8017080405f8b85003a008c09a813f170e2e4c0398adb047a2abc0058b8e89cf0f341e4885286f700040774379805206ca100c01d0046000405041cb8002008c10c8b4a82af17ac2b6851c81cf08ac20b84d101cd054611a80a081cb02a4082806c80070db4294854b09dd00060008002812b07045c7400b83822e2a000c0011716002c5cf81c10135002e00081c51715001e055800380e62aba000c09f000e000480180031055001e0018b83013e001c5578071002e20a40d8400780062e0c04f809517422e44299828f1005000e04f800304f601cc5578001012a03e40358ba1170e14cc0a4814f02e63f147d38b9d225e13245cb8efb082e0f2c314869d06f1000e04f81b1002e05cc0018071155e02542998ba08007027c0d8801700e2000604f8aaf00022e7c0018fc509cd000e0008b9f155e014c09984c909c213945d08b97079a000c5c1815702a205640a58b93170a2e745c3822d0bba01e4054861a800700045cf84e1174213945cb83cd155e002c0038b9d02b6053c001400b80022e7c04f81b102e62e245c8800b0a220aaa005caaf1722071c5c7832f0646000e0018b86800f2e5c20b8ba1099204cc13d80e50c521a74274837b00d2001c0058659045a089c4128b9280032abc04f81cb039a2e245c88b8f10063f14147828b170600045c38fc304022efa299cb890396071c4274095812a2e6c7d9810502962e1a04ac095173e3adc5c840959722027c0e28b8b012a2e0c1478876812b03e45c3805500ce0252274c41706f102560a68b93045a053c5ce85dd079e05245c280790266027c04a861d0cf61a0429984c9036e3f2c13d82e91719000e0008b9f155e027c001827b1006139e5c481c70137152c5c7400380022e7c55780a9172629ec0018b89038e))) (q (q (ReplayFast.packedGroup 6 0x102c1b28c111872161c1ec879d08e204f42058f851eb203041a2834908ca110c2cf90c703023c5a060c01122d2044c0604c8d8926452a09ecc39027a1004646804515d1323661c8c1107b2035c0899168827b30e423883d918220eb42328113027931260088ef2988715048a34c3b88e60eb429082bf857e176261cc5c7142930b60d5851c982317244d94c0b87b23da2602c5c71be930061ae8790867b0cf41ac4bfb89a237225fccd4d16f206f46be4bf585ee0a925f7c4711efd2f7664d8c46979306f46464bbd82c22fea57ec25915f92eee24681da812302440364a6b884a310c2378a6a976b2ed469a4bb98b4217025dac4d11a7d2ece1e9903c975b11b47ed4ba5a05a15cc7b44a6b884a32b2514c1c7167d0b261ec8de8830315e4164818089e313c45358509145113c628184fd144902662ba85710aee13c485180989743098412d8912973f348c2dd8d2c973b45cc73f8b6e8d2f0d8c23a86968e23156413a855b0ac21c425cdc5cf17451c5e38b82849733125c0b984c28e5b46d48db470d8e5a1c34093811f17512dde5bb894a972f161c8468aac83df07bc5e54b9580ee01f45d94b93821a3a925c8c2d7059526462c78990971f37942054b8d8af22e2e1f083df005d0fee1fd8e049713011c0cd4759885a1d625c3d0e916fd2e1624f81e30a3d2e0e16b81e504252cc6246818f16612dde4ac847912892d9e80b8a628ed71dac2d64b658b0e3b625a9c2d505952d2e76782a48eef06443bb4b41831a42c259ed07f144117960c885e4966f0e9c76f914e8e4707948a6445b8a4e091c0c6837a8233116c3918119080d2cce1d68f3c966313f42594b1da31615cc7ba4b178a6e17aa395cfe70e552c3e423909f12752c1e2e385c9123d2c0e16f8e4522fd2c0654f8fd722fd2bf62c88dcc95eb394c3374af1885e16ca575c46d14292b963b289b695bb1404285893495b7163428085ae959f0ac467b4ac3819e218a560c0cf10bd2af61c681d0957703ec5614ab780fe0842557c1b31f9608c410847ab85ae0b647618aae8edf1dbc3d580cf12852ac601180d692cb07545df49418402373215cc10d08da0ae2485c90b01aa2592491c92301aa2702445c04f097e396a426c84d01a2033c4a0484d9116035442649f1819e27c2557cf6104212a7e16f917694f7280c17091c894e7306c89e8c7e940711bc4f149f182c2006a114d143137d089611482251aad279e15886ee8fa7047c87f47cd8f9a1f4a20dc3d708f2106a4c8c5910b1626421d4c3a9238d0b0616b82c093b7141c8d0493f927e19b22f8c09f0be127662378f5290cb159c43249c788ea430a276c49909d900c605180309357094c778499f88e23d6a4bcc077175925de2bf8f4292e715fc60245598afe1562269c58f09a525be2ca8e24929b149c539493fa02642ea2f8c2f90be1223607b910a91130b64886487786860d3420541758332066c0ba8d84835711740d548678096392a09ec0d701b201347c840e3827a038a432c56d0aea429242ec23d036d136628184d890b711d421e48538a1216741b9848d0352135a428c59b227d213e2898d789097163427c85271d5920d62d08c99201e310411f8802905b1f8c8128ebc830b06bc0c244d98b3a0dcc26c482b86e62dc2414c16121fd20962bd8bdc90470b7c8bb811f17f5207e28181a91af5054616c815087e303541f84817803e0d4472b86fb22721be240ac0d513cd201623f81568ffb15f42bf8a088f8f426c5038885085628ba3c8c47508091dc6195816a8e7710042ab464b80f6192a387ccd51f5d1bd60f481848ddf0a7c150823d01391b066728c8f01f22cd233ec10d22ed0cce19985ee8cf7164433cc57b1d5d19662cd82808c9b172413086ee8c7b160437a85d10db6199431e46418a4e064436b865d0c7b46cc25846338ea2147a317c0af0ae645a2313c76b1ec5158e24685990ac5189612d89da8c370f641d691930815185e27091668bcb13e42c68e8886670ccc19891290bd90ae672a871d0ce21b1c86082b8822b045408d815508bd001e1e480068aaf0134677836a810f021c0f88be08a8708f478a4533805200b47b3836a8a2f013478444ef89de034406a884a89df2224067893e89d711bc5d244e98a26124c26184c1009e3b2221bc5370fe50dd61e5840f06ea1b0421b44e79d2217ba272c2df05ca278226ec3c71f6112d689f91af214d122616c9184886721d44b944118a4e12d210ac523076e08521e6d10914d1076e0c781db04f10dfe1d68f1686f742ac258437989020dde0ad866c869f079416b821485d3063c12d8e88856b11d477e429d8a263e240278f1884fb253445887e3129d08ee29a9146846f14e4050423386ca0142117c5571be108062c78a4483b72fb425941d780d62d820e5c02b0032035a0d6c433147906ae0aa8482833f15bc2bb829e82db439c28f415184a60cc209fc5a315ae0a7a087c3d71ed5039e835893a81930a0c20885e2818b0b8c84a40c383ca148a060c02f093e07a4057c3ad0a45026e2378a3e812b15d42b6829c80cf09047dd405f815a026a00ec7710f8e0b8c172885c800f0cfc1d24003a11a313a000c0af003a02bc0398aaf000207345cf4001812a01cc557800100be08fc5d080af038e2e245c88eb700cd000602f823f174208dc5c6807b047a2e4c10c80af035a) (ReplayFast.packedGroup 6 0x90c2a648d99c0a2ff486a42fd85fa0bfc0504869890e05542324213841e2e241094817996a101a3b2c50b0a0e2872393c86708151c4e0ad80a08e1711b45c9467388de3052335ce9f1f363aea313cad705490bd617a80a0825704ac0ff41d985da28ca064c46d11b102d605a881701920764313842113662874339890d1f0a196c335467392fe15ec089870b0a4e26d446d46279ec61bec37c867113660b948bb890d021a189c3b241d9a11a032440b85911ec61bec37c86710cce19cc17282610e2637b414086eb056e042c50e872703b2217e2378a0683b305c41e784770b2215ec089903103b2123432683d122891c9e7b186fb0ce221a43754673902e03247b186fb0cba26bc8a189188193032440b44a388ea3842064c0c90356284c0d5842d110103260d58a270b222204064865d0fd224da15cc3d50945032637d85070b5902d60d584e5016a25f4141885f136610842c880c908ee0ae432f8a150e3a3e1432e866b81961c9a064c2610b22260437586730cee19ac39080c9141d2606085810d0e62285242fcf6310be1bec37c8671121a45dc434c10d14290a0e0d58a22816b42344be81ab0b2213944c08f6318a637b437d86f90e0a0f3c33886b30cce1a2442f82610dd60adc141828100f202d411188691b123aec6e58879043a048c08f85fa90bf268c6e5885e930327845de88808c4f0b947b186fb0ce224bc3138f6f1e0a061c4b188d892ff276c497496383aa26aa40bc1ab130225fc40b896292e3285423c8a0e921b0b946f58e8b0bc611dc8bb810b0e611c2e086846d0e1522f60bd9050902f276c486470b8e163a2c3754765821a285a272c76512e21d9427289a28ecb2b9416f8765130117966088f3c835717940d587f30bca06ac40b859f05e23d2243ecc391c71205e2f281ab0ec2167c2b1cc791e9106ae2f2859f0356158c1808f488eef099416b8b91200246147e5867b99860a922b1c5e5173a277c0b582a918ed06ae0d585e5143a08e433d89b30ac6285233dc6bb062a33ba2b1c57d141e24c41eb856289cf120c27345718a6e3d2477585710ada30b416645e594422b3c2f282d51a35179643e85e50a4e284446d45e5959e10dc3bb887d159e19ec4d98ba111c2179233dc7610356161c08984891c2226c44bd8469125e19ec40b8a188eef2b3c21b8a1b10fa15ec0898a11021a11b43bb870b1d1645dc16e866d1dea044c49a8ec111b91dde089890d0eee22f22f2c8db143e17944984a1b943621f2470c5370b4a12644709180942306ac56789b585b22d9243ec933136a28442c7825b10fa28946324d1b96ca06aa644c6bb06f30de42414817891a16342bd8816959f21ec4ef816102d62cf42218ace825f04bc2284c7790f6283c4be816118ed31ce6448d0f19be03f46394d0f99122c220a0c2f7028231e25c7ce030bdd2896512887d085a28420d5c1ab140d0dfe5f68b30835706ac2c1837f0b3e06042cf85371e923c8c1828482802300445c74b8d80222e325c5c0111715219e0088866866700441994533802214ca677c011219d08de008823680cf004403342038022080a675c01121f532e60088f5c996f004485c4cb38022460a657c011233d326e008915e950b00445424a33802228ca63cc011215130ee0089154987300447aa42ed80220bb25b9c01121c509b6008826c92ef00447b346a380221a8a496c0111fd9235e0088e72908700447d6480580223ed2127c011049d1ff60088e928d6b004471340a180220282017c011005d12ae0088de483570dfc3fe8a1d035629c451041ab944212ac29386b50a6e3d440f285750ada3c5c70a81ab0bd51ad64558c1511ad12ae08986d30de61bec71486b5095625dc49647ff96e61ffa258c0d501a2210a235c48d031e12c48ab86dc86ff11ac11cc0110a6e3f641d6837f030620140ef80a0830714dc1d6837f205a060c2b682391e91304677b84f495d305840678f0094e3471449847f39af215143f94a09887a39323f0c18f091a09647fb8c7888d711ac2cf87e1140a26bc504810d1256063c7a586f68fc311ac3fe89b3142a004450e87e1219e0f54498856384b6044c50f8a0f15f219942b14a1ba386246215fc0110fee14dc50d8e11076242a415f851c88d7281c50a908d144211ac49891ab1971286e0088fd90a6e15942b38f490bd6452c0ad8faa943313dc49f8a18941b126489348e19dee449a251c64d094600823f3c51519411566008853719423f640ab851d1d260afe2b68f48822717142e38c1102261f9c50d82bf027b161439c856f02790afe2e281130b8e286c3f38c11057e0f6439c42bf8022044c2e28a270b8e286c3f38c11141a0eb453885690ae615dc291902d018607a44708b8b057e044411b42bf8b8a171c0898a1b08e6304415f855906a224dc57480d5032201140238a8094e3171408985c714361f9c6088739802245a40888f69075a11cc39c82370b9b079c290455b802245a47b483ad058e3c4c2904559822630442e6855b0b9617148008559126d1c960f290570185156606a88e10ab21c92089cc110226167c2c18c39030314dc0c0413d802246fc2498e3d027a3dea3cec5011bbd0d2629b902c827b02bc1b381e905862e32089c113211a044c21d8c110a6e29c461c813d0ada060661d8f48827b14dc8168c38822730e423883d9027a)) (q (ReplayFast.packedGroup 6 0x34246f1464d891a1932096c16102591d161a8861a8e831d143a087b09a130754085862e992711dc2948ba494e70b2c18981538596054c16849a594e6342456c4875885636ea3a2c9d313fe0b7c4cd44338e8a10cc1728875134931ae0b089fc98bb324c1c68ae297ff15f47074b6ba1de1472270c4e10a3d2bb61d58522852b0a54533480598ba20145bd4ab5871a06e2151c2a3156929ce53980ff01f22ffa523ca4715da2dac6354d09a27a2bda45ec535230222f45df4a0d8a6a283224bc49709890a8e38681bd0545019e033833899ef05ec30b914c996b39747e48330967b32d459e4ceb8f2214942554cd798ee0cda65ad07f18c9314e23a83c2968b120465a4b399ad203f464744cfa09e314a266cb3b070a2ce2265c4cb099a133c6e044cb9aca132c6b7447d88fa2cec2658b4499733bdc26f8f6c996b25c46e24cab8a3e14840428c489453342c5bd80f919551f6e51487db165607046964a299aba28a468b4c95809a0daa5eecc9503822f7264acc3701ea3252033c7f700cd11f6266847c9923324459f4cb19b320704648cd75071235da63bc09f02c925c64b88a2298d72bb48214c65913e10ac5264c539b622d741c48dba985b19140e94b159632324458a4c159ffe16ba608c46d12a104ae2e78ebd048e062c09547d39b8e1f4c33742b98d660ae21f7c55d07dd0656279836304be06540084c039cda2cd25fac46d14ad28ae1eb8a2a969716442d786fb0cba1ee40658b4b1f992f0e16f8a9f023e469a5e0c46f11092ef60c78edc972b05843948b61819e09e40e381089697061c279486b81aa033c435406f80de06d2572c44316392b760e08d8a91b323644ac4a1787122d82392cdff13f1153e1a6840489e3160489d40b58b5602d20a0c2f10281125650b84f08837165420d422f8a9e08ba1fdc2d70e490d1e1a383fa875311cc1d4435f892a0d7a519c0791729271e1ed89c6827f0a9c09f44b58b3612d21bdc52706f50ba628382e8840701fc10148358a1e20d2117c5cb045d021e12180868c3711cc30d4a2b8b023fda509d0811465282e0678858900b03d46554303860a0c0c40249e781ee0a124d6c66520d526762378a3c8fab03542fd47c9914a216417188728ecb16442c6899c8e4f044421684630aee2fa2216c11108c90f8e3e487d4813315ac04c42a3980626b41518cb085eb16447f940e98b1a03a214acc6b14b10946237898483b3270c2168862835f0b540ec417788de28ea074c58f0b22263a063ca131f0902de71688aa808f03a402385a70eca16142d5800909ee0f8c0bb8dd7032a44840d78b73005e12ac2bc889d097a279c05b8bef018d06be248800909ee4484260906f035e0d820bbc3e3008e1d9407485a709ee33540bb8727018f00240238765196e094407484f7224239f42d385ab088641fc17a82b102d6031c14a42f5801232dc2d382f71fde384c17a472788e226bc25e872687c703a43b2836315c90d7e1af84c086d31244807834320dd03a60748009008e1d9465b83070b4e16141b484bd009e0d7c5b9857912ee0c1c2d384f70bde282c1f18029113a4122505c00908fe02821b4c30700120da44bbc30901410da61838009196e169c2f784f7145605641b440e98012011c3b28cb715ba16ac21d8765008e03a40048cb709ee444c50584c312ee2d2c05b8251056242225a5c5ab0012011c3b28cb709ee125c44e85750ae616144f340e989ee002465b84c3092e22742ba83070b4e0bdc7f782a5169603a40504b9d88de24ea4f3c5a717ea279a1b4c00901410c1e183853f1ff10d861b0836897130d8c2604ae589ee131a1b4c49106d22602393c4f72242161400484c10ae615b439342a181d20a8246cc92105c224a20b6cfcb02d922760d990e720c114ce0b0889c818f236405b80d70096031a17ac00909ee0bd4260804f16e614cc15242f58aea0bd2063c00909ee131c26183691971011e83f9149018e16ac02382b109ee1d9414f8b8891b32d7462780ff19ed21fe73e8043098d0946280850b10fd011e27b876522920a7c83f825115ae2b9406c8047077a38040d14047853e41fc26384c1092e011c0cb8e011dad011e06c8ad7002a011c075814b03450a7e1b18f932315094606388d920fe45243b28585001213dc14f8ae501b228ac1af836700862dcc1288533054a15bc5678cd51d923e641d783bb22ea176478e84810656444481945339732439c898819684a3161400484f7098614cc2b9856d054a45ec87382510a9928ae26384c10aea15b417ac49714560a9214fc29f001213dc5ce835f06ce2dcc14a856d0986065c5cc82f505352e7626384c102ee15b414a4b8981b2313c28084ee95cb002417ac2f305e925de00484f7098e0d7c4bb429f8672002427b8067a262019c0a8429585420a5414f4a2ba1ce3f242a648d98a1628aa14acb992205031e2d5876515ca415473b804f092216a42c2800909ee0d8c1af843b211a41bc5b981af1cfa2e34017848120a63e8414a80c702d623646848c5b023e335a572d0551cee013c24885a909ee0d7c83781af032e2b3e16c83bb0ee5289e2828bc09433141c50c4a25833e027250dcb6714ad28662808a6c942f141c5e14a1387b211c48c94a11a36a3a7a4edc443201926be2c383d90af1268e40b802e9303161c2558cea92ff126429a902c921b) (ReplayFast.packedGroup 6 0x38ec64f852d0a5611e410e43a99326450c51a4399816a1284188c9590d12079416b8929122633e4866852904863482130c2bf064e02d44c885af0df619c4130831121b2266c4ff855315fa208c4e04311816a26443a08e43208e373406a90d684c3424413042b993c6450c4ba4261922e16bc37d89cb04c215f44a5893b12260ae449042bf875a0afc1ec872f133d0bd60aa8486857f02d400785ab075a46040d783a9211a10ec1c182ab1bc908e61b98429083502ce0f28a72801f003c0c48c8904720afc05985ae857f22cc0c488fb0b8e1be40c487e68473003c0c48c890a4e464482d82f50aa106267ec8537047240b42b9856d0ab63d22059c2bf2109003e27a800f0312241423a85af0df61b5c29380b3095d062600784f50b5e1bec0c485af11661bec32e8bbd118506262e284750dae149c834903120b602ce18883d90e721042007c4f50b5e1bec00789050b5643742938943144611bc7c1400f89ea16bc37d86b30ace003c4738e050166459445540b386aa2d1a007c0b5075a460427a84470ace19340598e050b5610ec1c08dd3001e3762059c5cf0731003e03e80590b8a16bc37d86b30df215f4412877b117e2bf47e68259007212940c485f90166003a3bdc8ab115a0d546f6464d875a1514453902d0a420b6c2b982c522d1159e2e2852720d2098227ac58b0b2213d448b44af8b5e464437d8c11232240c42e38950894716ac28a40b58a0e02d215fc58f0b221dec4604261973a379a05ac0b50b0e128c13040b584c212bc15f80b4835f11cc18880c2816b1fdc12981af05b21fdc2b180b51336164405a85af0df619742b391431335159e338865d169e28e40c389628ac711cc1d68e3d0ad2159c22f8ca7205a055411b44af84c202d415f8958835f07945c1849d011a06ba1fdd05b07f5104623a83d9075a186c8ba835100522dac257426184c2193482c84751096158c29b856f0ada16242d2851d0a3e075420883af0f22014421080cb15ea23323f3c901118623c451588fa882316ac250841104861f9a425c0b509ea42cc7e6477b8322149c832464d84c2416432682390ac62c1c82d8589210616b437d90311165193605a895884c302d4130864d016a15c4425464d8ae22562130c261016a15f4250877b0b2223141939191120a238447685530b5a232432686fa918b02d411c884ba32224123bdc0b504a213d411c89930b8e423c4708553117e212c4c444f5a3222312130c0b5173a244c2c8895904722c1c47082610a4e36c21fdc57d0da63f3c583819111950e6675386fb0b8a15f460b86d323622e72061c3ad01860fec2b9855a85db0bb47a642e988da23ea05ac91f093214d45df918102f60ba416c823b16ca0ec42ec83b30aca222427a818706da02d47e68e08816b128405a8ea70e021a842d5891321261dec1cc8355123522fe2a988be923f0ba416c8b651d4e1bec32e891f177a38264c280d518e9247e16c88a716ca094c75387010dc2244c48f893b1d4e1bec3598d25804224c248fc4a1129e12347ea90a7123e14a40f28d21970a084a453ce3d0ad2159c45342e99d4e1bec2e2857d05d21b4c8c78ea70df61b5c82d8b9d07b2229c82c8d250c350ba675386fb0cba149c6908bbd05d1348629388b291770f64453d02d1ed214a486f477b9d4e1bec338877b1a420ada174c58b114e31d417480d51176416445f402186aa008237ac26b0de937fe37d87050cba19c434487d299d71c8467c4ce784ca30067a68e51014d2ca606a8279095a2ca25d9c3011bfd1d6606787588bcb2efc0bd85e495db07546734a2b891a28aa3ffc0d30ffd04f68df813c8deb127c37a449b86c633aa0c2c49b0309127624e8aec87b70f6c60046c58b8e1b12097c46d025d158e7ec85628fc316043f04b978b062e5a53bc7a90a4e221a217c389154510962178552858307941608a7684c3229c45488b5115e22b4130848d084915461178679031a171c45844258af610945d9422f845e154433c4a0d9dee28324d6c9ad0db9250e8c889429c0b16ac849906900b931be1568330810b020404284628c4f10bc63742cd84ca189c1664a399382250c6c18a389bff14dc7fc4df58c221fe45934ded915a32b4457418584ce0612199d02f1d9e0a6a17bc2f70b4e0cca6c8c26105792d1e87588e68aa703542a98b470b5915c616a82f10ae12d7669c8b5d038e36426f3c9170cf1085616b81e5042937961868da91b7610ce21984e506e60f8a6efcfcb212d372e7e58b48804310bc0104dc789ee3d3a6e2c071037d37062a6873504a923ae2a28a46849f093c3f348e98a824532394c6850e511fe630887f91675179629b85a509321792471c1fb217a4252007c341001e0e9a326c8e911ca23ac471864c9b6303a433c4d9f8b4a150435d85ed05f6120a67bc18d17fd03be73f80ef02963b5a5ccc1b519ee2e626cccce1191603e45974d89821a331a0bfc1b502f605fc8a54d8586e6207a465c5c70b92232a52ac4f71e31150e2a184ec90c3171c2e48860945b29545164d7d8afa3a32695c5371a563d226bbcf231dc638e24d3c5c70b92269a6aed1730bdd34ae78a85ea9a3b004c68e4d2589163d7a68ec02706d644925b6cb6d0111346e2c7858d14a115462a88bfe96d7122c5b54d0b88de29025b6c57316d9150e2a085a50d76150c2f647b1953e))))) (q (q (q (ReplayFast.packedGroup 6 0x166416b91c904b6173c235817710be0dcc7cb809b211a32940e3824888ff0c9c1a8847f1ef605da23fc713133a07fc2ad82d72392173c235437b88de28ba094c1ff0ab60b5c8e4876f0bd219bc1bd868902520c7a1bdc37b031e05dc0c3871308fe26722f4c37b031e05dc0c38713133a199423fc70515b63e2404d437b83fe156c16b91c90ede0c9c74f866b0cba342c34285a706360b742f685ef08fe17a461c41ff8ede1c4c4ce8247031607fc0bb848d09fa1f8c1bd86dd0cca21e413c41ff8e2626743b7818b048e217c28181ff0c8a074c0358bc083ff1c4c4ce876f0316091c2e786510cba07fc13c88790e0a2b6c7cb809a90f31a24464476f8e26280c16c82d5173a472412d855b133a41cc33086650db61c143f18adb02ee213c04d471392fe0c9a388c5a10b7912c62588879019e24aa35cc4231b391ad60e08acc8c230f64389457f8afe1c421f7c6b907dd0fb60698b9b07d9177e50280d5125d14c630887da8773005c78f42cb888e1202001c4450005025675c8f9903ce099414991ad05d60b5421b88b7012a14642ef85310d6a30ec08888e116ca0c9c39680d9008e06641dc82cb183e1dbc53b882487732a446718c290bb2049c1dc8bd891c33e640f38eb905aa0bac04a85190a62099414986b5022210dc2ef91ad116e066409f86af11c20b2c1e68d5291c32a340d2453198760cd2165c2b304f60b2c0a3c22d079e051c2ee853085972a3c0d2409585aa3e640f4826523020b2c17589070ada238404a49078a3a0b547cc81e71d720bac61d8549066922de8d68493116e14742a290ec916f0b5462c46af8d5e25740c788b68d5f257448340078d5e001a48dcced0cdd1b167ba8b89030e13dc71045e387ae11e436242158926085400542818b2e0a0484585e28e2f09640d4871720d5245e6f788038922143c2d0906f100608fc7058c989197197435988ca91c71acc32e8c1708de2ca2470c2d5059921461728850919709d42b090269193049c75e44e98e4613a48a642cd84ca377c16642ed8a260b5c6eb85130b462274166426b85aa0794129821304d60bb2462c49923023bdc63d48c388e63bf245fc57d0b0224ca45acb1f1a520e3469647d38d12199433b87d2914f24dc74f89b6911b4414492484b86e60712070c0b101c120c615485a30561208e7dc854c838b07144118b7503862cea411c1cd038235ea0e2cda1169a07146ad47f99cfa010c26247ed80b201f41e28e828a6714cc4fd47b18a2222f23bfc5a121950e662d48398845f2d6c5af844915fd03f6023822e81f703ec07e8b1886ff0e0c52342ef8fda0e1c1ca8b1284db143445e424186fe2be2059c2d70b0a030c249872303ca2fc424e8a1304da09047b8877f016637a4177478f8b023b6a34ac4df0701187e30f8695082e0f2c3c782e68c231ec4308882303761fe42098ae290472c9c2098ae08c2318440e381c1190120560a6814f16dd1ebe5fe87af102a22340808ade902b1ebc55d8ac68f631ec42098c8317922b9a402c24711c51fb667f838f16211f9e2a48cb28fab0b3c3ea87e701ee040c57381c315c51f9e5ee8b3f03862d423eac80501ee040c57b417b82f61e3410847b18ff234a23cac85d22ce38e230cc16113bd067e0508619029a067a3bdc4f507051d06029805916b112962b784a48c9735941e58d6a8447011c18741e183c206120b8c1710446192a165cfcb22060b2a39cc57317d612aa397c4731b851c6623787d488b3061c00543018b0a169c29b8f49191a17ac7b68309060231b422c84828c6b143431a471388e60eb48ba43698b5241542868e7706d2013c8ae46ed8b4e3d2464683011c451b9e249902c8cfb21946fc84c082e705cc0b644e189322ae4270464d87ae301231ac5a9177e2ae43ca4567831e3cca17bc2d905ed158e0c788b48ab711bc4734551831e0634458452d8b46160c512829a8a0f06340c7883089eb072c43b413f84ca0bac09f8eb889db072c4e344af89063fba252c5730aee43c2217c4311a250f4e21183d2883f09947a643d387a616644b9441984ca0c047a644118c7e314a1d4ca2d14dd0e665069180869f184c7d743118a6e3d2438985ea857f020c55b42618832147c0f4802e849f10bc553402d805a315a101c52719ed055e16c856281d31b9c6498718819b0d4425940b5a32e05ec276400f8a0e003a053c7b1205a19dc2948cea811b0b5c0f280a7069e127403f808d04da080c509400f8b56128400780cd1fb202d416b82c104760c1412740b5819a062429b8c8904c203a405a8e4302ae16bc6e686fb0df219c415f8bc31392270c4e785c714550afe4b5899720fa123427841578afa269c8e089a912ea27cc4fd89eb021a12341eb86ed0c6a1b2c23b84510742055a130c0b5019a06244a58913125224842c8810d0b5e38cc54f40cd801e03346c684a1016a003c15f82610732266c3a089d3062229721cccea70df61974721818f04e50c46086841e84c3245c2d786f90e0a37ac18889170b5e1bec338894b0e82244c33e8920819b0afc05a800f0942098416b81e50476318c24e90870b5e1be43828deb0d120e64066899b15fa3f3440a818705730d3c600808d04d9033605a90870b5e1bec32e82b9064e20942d787050d121be43338deb0df61acc32e80cd07522ca44c287ed147a33e47bb8ad3219a) (q (ReplayFast.packedGroup 6 0x380c2438447074e1aa4348835b094206aa013c69b0d3a138c3068091221d001606b8c2f02ee0adc0138d65000a39b466740278056014a002c027000a04ec05f8d67014a1fb4740803b229d00ae05f8a931c160d3400c802b077e00f2029c0d706cd00f608a8f590c7d00d6288843a804f009c01a8b350076303c6b2403b800a035c0714035856e358c01d8395006900ee15b806300b6035c6b180050076359470589c7087900ee01b80d7185e00ec049806d0c0a02fc6b383c706da204430f8c8f00a635642a484cb0069009e04980d7185e0adc6b1803b017e359c01b803d191e015459a80271aca333c0f840278432382c1c08a0f004e0e547908d6d1ac2137c1168d6e80b72cd46b180371ad20e4c43d4055807a323c0298d5900aa355c11385491add015601e8c8f00a6356406b8c2f024e46f45ed4053843e086c1108d611aae35bc0418f0c807b035c617903900b6138c3058093056e358c01b8ed5006b35b4003c54b0a8a03ca002c0bf1ace00141e28d65000e0df46b14007829a02fc6b38005078a35941e48d6f000e35a406b8c2f03c62cd401980e50c0e1a3c1f3833f06b1001e6b4837d1ac60e4401e4005806a35bc0a68d69000e001459a80f5006a35bc0a68d69000e0e141c88d65007b1a546b64007806a35bc0038d61027205346b48d6b017e359c03e80d7185e00f459a80330152014c112814b150900f601a8d6f000e35846b580d7185e055402a803d04a2089202ac14d1ad2035c617805500b2323c6b2837d1ac60f9c1964155815a0cea01ecd6b006a35bc0038d61027202fc6b3807d01ae30bc75085f702d22f6c03f803d023e18fc66481ed02aa028411a824d1ab10cee2a48d5880a7014c19e4035806a0cea19ece6301c900d601a83bd1ac50cb605f8d67067e035c617803b06b21a3434583a3088e047c6618cc8806b02fc6b3807d029a35a40038d61027208b401a805b83c62cd201ac053072602a47318034800f05346b480bf1ace035c61782b71ac600ec1f3833f000e2cd41c98c9d0069001e06b8c2f1ad6001c6b7805b02ed001e06b82b71ad6056c421815d000e1ff4040807f0eb9001e05f8d671aae358c6ac8e7d1a223e7c003864e83c705a4196414d83c635ac0a680d7185e0adc6678127065b39b45ed42b781ae0adc61741e39ad6035c61781e3056f0ef40bb41e383c6029605280a918062f6a0f1c0bf1ace05346b283c50682358c19680d7185e016403e81e31d8e086419d807f056d0cee06b8177185d0cb634786a701ae30bc01d80bf1ace0e8c1ad8447094206ac240425184a22a1215bc0a104a30554128414d81ae05320e6c869090105367058381039a11cc43b86cf087502fe06b8c2f017e33941d9817681c705341b340bf81c6035c61782b700ee035c6178037017e323c05891bb1ad6051461d82191dee359432584170d32028c0398b34864f0b9c20b86290d3a3c3a05fc0bf1d9907c6774806c839b0de41c0416981ae05a20bbc12717b5053620b81768297035c617814f02aa09446724035806a039207ac0431ac503ce6b782211ab1035e06b80d881c70ecc5ed40d781ae038c6b2837d15261e442b785770d91038e06b83db1ad2038c6b18f9101e5038e06b8d6907ca00dc1d783631ace0d040718043166a0e340d58375014e35aa071c3af1ace0d8c06b8d6907ca323c071838d00862cd2071c413068200dc0d58375229e2cdc6b5869b088e1214271815501c6332206bc3e5006e00fc2008b351ac600d406b80f51aca333c19e86930c1a00c40368bdb01563c9c6ac40f589da382a06bcd63007e2cd467280d7072a333c6b684430a220e02079ce0b1aca0e145078413081e323c7098d6a81af02a401a803700da181c347833d06b2359419d8e0a806f03cc6728073166a0c9c0398b3501e633940b2814b191e03d4617814d02d631dc1bd8bdb15260544795832d1f1a356406b86ff006e07c46888fb71aad035e0798ce502ca05346b08a9302d601cc59a814b191e03d46178f2b065a356410f8dfb1ad604cc1bd8bdb0146014c03b860f0d4a07341e78d6d0a8a35ba05ec0d901ae02f4202437b81e633940b28e6d166a014c1de8d6301e633940998149029e05340a58cc91ad63584647807901ea30bc7938d59076602ac10f8d67067e0f1c30a84dc864f35a459c81031d9630ba090c62b021103ce0908b35064e323c079803f185d0c9e56b832706cf332408f8c2e864f04843728b348243018c0ae86c1064e2f6c56b8120864f018c0ae80ff185e3c9436042b7824a3322128c11f199100161c98397071a358c6b680051ac9092677086ac8243048466441e3826a04dc664817795ae323a0b4c127185d04a60239046824720540b440a782b2121a04dc469025209440f18d0b014e05dc007809b0b063bf4124855b05b23d645018b9d239229ec12c818f0bfa048c5d34249973a04a40538177001e026c1288bbd0cc21b6c3f187b11339029e094825103c6342c2cb832708d216140538f8d23920b9412485e10e3a19c415b8d090dd5092619385290dcd07fe0c38dc6814f078c685812904a20c9c5018493014e04f48e441e383120c9a094c1ff02ee11a40948efd013647145ce40af9ef6124c05781e31ef20d9c5c541ff88d21dcc094cb9d025213dc0238f8f013504a623f81290e2626740ff855b06f6) (ReplayFast.packedGroup 6 0x16a02ac05900aa016a02cc05913c600d4473818f00b6026c52080a3137a099420f81af1ee20b7451a810b1d4a28ba051ceab174e0754085810d0c5e28d202cc18f007a144401e805b006a239c16c82a704a6016410780731b95016e49d888500b628ba048cde10f1a083a02dc091147a261412c859b0cfe037c02d8284812300d4473803d01221444129874c812300f404885a10a22432a048c0911476261405186690cba2ef449d40a393c6261449d803511ce28f48bf89bd05ae096405289ef05ba0b0452040918146024401e85130efd029651e867f0cb1028e01e8513186215b4865409381263f9401e409380b202444428a0700d639f401e8093147a028c2dd8a2f0f8e0e0441540a39f1e00f2049c03d0b4610f42e04091930a1d1c33f806d8552001202dc6690cba1fa202cc059141200f202cca3d130a1d1c2cd867f110a39f4002893b04b2281c281806b03a231145a186431c0e199c4f38b3e807b00f402c8a3a807b28fc01c8985006a239c49d803d148216443f78fc10b5e1bec37c8fcd0ce237ac0c38215015e26f451a810d0dd500f651f8039130a164401a88e71276016451d8585007a26f47e08fcd18be16bc0c386fb0ce22f0c4f18e1108e628d408689631e8d016651f8039001d00f649d8039130a28fc01a88e7007a061c7e68501188628f201ec035042a239a01dc30712ee3fe201cca3f0072278c01d89bd007a14a402c8537148101661708222807b28fc01c89e3007a290402ac5a70fde014e1838310807b00ec4de8047007a28ec8a68aed127500f6023803b137a3a9c37d865d15f224ea01dc03511ce1fbc17e841e807328fc01c89bd1d72042c175803511ce0b640a88ed7110a057449d803d1482463401d403d808e026c8228ea6807328fc023843714823a9c37d893b0cba19bc0678884806b026c01a8a3b0a4e063401c8a3f01fa003a01cc0350072278c0f6893b007a26146bc813f0a2226f451e90f317da40ea01ec0351476281c284893b031a149c13d906b0cc21b6c3d88f95147900d649d803d0072278c0f680530072278c01e884f130a00d451e4053909e013e48b8e76807b00f4520803913c628fc02780471d4e1bec32e893b21e602544de404f83da014c82a8e77009e3b245df4053947e261451e805315b500f601c89e30fde15c429b89bd00aa32dc6578a3d147e1634280893b031600f202ac03913c610dc4c281ed0fde28ec0078a3f19de28f449d89ad207500f6846876a8077169c166403980b200e44c2803b137a0b7c04d85c9007a28ec2be80551bed016602a8039130a00ec4de82df0b92026c51f857b1bed015601d81ed0a4e28ec02a8a3f0a263e2478c83af21f901562938a3b007600e44c28591048e26144de82df0c060c6c0ea8683191a45346f58a410a52436a01dc039130a00ec51f8591140e142c2d780538df61974073403b807600f6029803d048e00e44c2831703da22f45cc86cd092619fc6af8a412236428417183131ae1014e01e8039140e22f42818a3c807728ec293857d0076026c2e8818d007226143328edd127500f61238039130a07b427b85130a2228ec51e867f031a1f0481d403b8b0617142e38a41146a167c0c04039807600e44de803d00a6149c51d8a0709d2140c29a8a3c80a7221401c89bd176629042e2893b0b02091c04d86d30e5100f601d8039137a2ecc52085c51276062c2c08247013600f436985d10c8a1a1433281d31d7a09e407f8884807b149c7cb8a3a807700e44de8bb3148200e44de803b0a4e28ec01e8a3f008e176c2f3813d21ad00f601d8527147628fc0238039137a09ec0f6809b0a523db48a686e7074207a451a86ed1482162c75386fb0e0a1b1c344824712760c6c18f8147089e112c08f85611b9900ee51f8047007226f404d88251766290201cc1ed0fde00e4123893b04b641cc0c586610cd61b6c52086cd19de144c81d8a3c807328fc49d8047056607b48c88a3b0c6a28f42c685af0df619748794037848e0b8c80d4035945e167438b80df110900ce1c98df91a4d00c60c688ae805720f40c58848804f2bec65e81c1197d00661c1826f2149001e53284ef035a313a002c00519ca001c00c8026800f001c705834d070200ac6b18073166a035c1ca83931ada35a402880348033001c705801901ae30bc0398b35006e2a4c01990d1006202ac5ed8d59077e3cba019ca0f017e359c1e3802b1ac60cfc06b8c2f00e62cd401980370c0a181c345868f06b60e8c250847903562202015c37d000f00146728e011aca00146728c8f000e105c013cdfb1ad5001e6b280bf1ace0d041e2800715961882003c0bf1ace35946478341078a001c06b8c2f016201640028ce500fa00dc8d48d611cfa344401c83a50d5217d40b7892d1aad001e6478d65017e359c06b8c2f006e2cd4019803b000e009c8a74007807600ac59a8c8f017e359c6b283c5071e35b406b8c2f0162001467280bf1ace01f401b8a93077a0eec0038bdb01461a647df8143199235841908166807700ac59a8c8f017e359c6b283c5000a339420b8d6b029e00ec1b9838f1c06121c6b684470bb6151400383a7049235ba01dcd65000a339405f8d67006e380c22383bd074e2f6c3548609006100ae06b8c2f166a00cc64780b1017e359c6b28341078a001467280371ac6333c1938d6b029e))) (q (ReplayFast.packedGroup 6 0x3b24123914d0a5200dc80d891305ba23642d182d3027a19ea0f1c2091e9e007c4ab84930e6a013c6bc8371122624c44aa81a903c6211a104c209009e2554498895309f6007c4ab87330d9a026c4a2838106e637546058b768413013c4aa893112a613ec24688b30a4e007c4ab86cd12b217143968bfe809f007c4ab804f03e314d424c85111b81013e00f895703e20a9c02741f1803e1b3c4ab404f803e255c2888913128a013c498884712a61cb40cc806b0a12037c5978f1b1915078e281806b10fe2d0a05fc5990a06312a00fc01f017e254c007878701e714dc01d40bf803e03cc4aa849303c614dc6468571086e3db46f08913035202fc0c481a5128a0e042f889311c3a0ca41b987f91be9078e00f80f30b56078c4aa8c8d1766378448982ab015d078e00f82db034b161429b80e3834a3db200fc9590b8a03cc4aa858d1166038c4a984f90a4e007c33c83510136416c042861a81c703cc0718a5512b225542c689310b5e1be435e8f7b1296251484190e083b3003c4a940f381e6254c00780f312a622cc39681d90a4e4634336892905ba259440241d981e61cb402388b312a6149c2d589591d4e1bec3288bbf03ba0754857892881e71e1c65b905501c70d444ac858b0b560d8c498809b006a424c0718f651995038e1d680f3128a43f40714157886e2554023878712c21bec35981d90a4e22cc16c815716ca252c692803483b316ac0ec835101c215ec5d68fdb1296186c04d41dd92ae011c8c689591d4e1bec4a9816f03ba46040f183ad07f5078e4ab816f01c21e1c0f181571295078e2bd8bac83bb011c3c38527116610dc16c815712b224c45b2894b1d4e00d42ff802083b3255c02387870b1a076429385af11661bec16c81570d662d948498cca83b3007c4ab415582aa01cc423878719de25544a281f1126105563c38cef12aa24c40aa85bb108e01cc035894507020dcc71b415592621e1c6778955128a0e041b9884700e638d20a2cb0301c30774045c9d102aa31f44d981e3139e13fc2c685ad0df21af438086e10d42191c37d86b303b2026c01a87bd0f7e270c2fd83730d72387c045835306ae02c40a28209073a02c43de87bf00d6038431085f312420974652420986e606a426c81d1039e135c11083cf00d2123c73441e382aa07744e88c7d03b200d4084905506a213ac49041dd82aa042428981dd139e3e5c05541dd8992082408441d99242061c0ec89d103ba04244d991710a06273a0eec155006a035408489b303ba078c431887f00d62b620f1c18703b22744289810883bb055406c41d982aa026c01a810918fa371c2a9892082ab04240aa81d9030e2b920ecc92102aa27444d9850b03b207744e7858d0b5a1bec32e8ac304f107766c38108832b11d40ca41558212144c890815503c607720ecc10903b227440aa81d913a2042410781dc8213218c4d989cd124204244e884350a0a086c4d485b30df61c1434487030c5a19745ca421b821227444d98435139a003c2828921044e233416c843713a63a9c37d86b316ca086a113d0690c82274c37d918d0b5a16344e7410993660424113421b806a026c1aa842e821324844e6818f10c601ac08480cf185504264e6821b1af214444e788631242063c7268421054e18ac0678279021219840ae86db06721f8c46642279366273449089a9031e218c0358161019e30ac31581090856270a112c18f048e190461641dd939e08940ee89cc844b273c4b58513136619f44e18373043f466c40f421b801e27443d881dd139d083e28780aa83c7200c62041559386144c4908863041231040c381e302aa0da2104c513139e218c4e189b310fe07c61c08ddc83c700d404d87fe82ab144c6eb91211366270c1cd847502aa273c44e83831cfa212a0eec9b30a0625ac0d489211c86063c431806b11ee07420d7cd051a020e2458c41ad88420a7c58e8363097610347f480bc830314d446241778a1e1c420b7c095001d05a67778e7f0669059e25884ef06e621120acd117098505561048772829f06dc7e59036829b151401e414b95ba2d520a1c8232299045688c911482230d8c28a40ff9cce0f0a042c08501e7062409e4085810a03ca07ecb411212062c4af402b8a0e00aa079c473075a2db43178521022208da06dc3db134502161d6847301e617647c682c3058a118c653856f07b202141e18eb30a2e03f42a28733211a10ec0d1408588e6021407985d9058a118c65383df1c160f841ec8f8d011e036c31f80491d6603f42a28a8502b21ccc21d88eb0f5e21ea07ecca70ae640b2079c56908e6117c21685650ad6175404180a120f6121a042c0f308e60b5c2ec877318c61c9c04280fd03ba028207ec56b05ae2e44181848681eb0a6404e40f3810a0b5c239845d0bb20b5c2b58be92002210c168408588e6021406140e79cfe3572072c0d1019e243a071cdc70c4d035e63c8e38815f06a400240ab892213041be88348153243475d40a5a142235a051c573097a102a049c47913e9016e2c68c1509a901565b181c11b2d00f689b8b62806b24ec01e8035137a221402c8ae913c500f602d803d00aa144c51d405b806a26f402c89e305c2290485b803c806b015451d803d0126016c01a88e705da016c3f782fc8127015451d803d22e2061c049405980aa28ec02d884f0079015602a803d1f1e) (q (ReplayFast.packedGroup 6 0x252444a80cf141e0364518843100e62b520bac1510062251a0a8c18f05d9010610b804102e901c609e81510b8215bc5dc85c31c9a144c03887c70812101419887090bae0c84107c54b169101c603885c30a2605441818bb91bfa063c1078b45189e34e47c8834e841f313c01f8381099d01c62e18513143a0cb45dc8e4d00e2263442c83730856083a038c151065a17042b78bb91c9a06a403880050f8e0c842eb840482a3170c289833d143a2ee46fc8043065a0cfc0a88e9906710cfe0cc833f112642fc479433f83320dcc43a802b1a690cf6196848d06a20c0c2e184f703b50cee64884cd07260e346b94331807e1022196c5c30a2617042b7832d067602ac1818bb91bfa393419881ed03320cf44d08a6d01fa09642938a8b1c7d0cf62e2899714be09642938e3e867711a4202809a86632ee4726899701560c0c2e085890ada2ee46fe8331031e30ac67d871d0cb63a2c40d8a67120209ac07082e51e0a075431943319772297a196c0ab0606170c27b8bb91c9a0d441968513132e297c4808259032239ea196c2d907763bf2189c0d514850c0e1898303177213ba189c5c101960c4a181c3031772170c72680af0c2e0c9e6f081b5002e00a4655432190ba1e341984071977239340d480050e8e06d43c6801700e22d72068c0d1108d0c0e06585c10ade3c0c18143138ade3c0a181ce4d01ca211c72680e510a90bf63a3838304a632c45798b79082e2dc217bc4f51c150bbe6e781aa85db062c47942eb8cde0382164c2c910750b7e2cf84e685930584469428184b242b4171901d03760a02161cb490b760722160c35507d90aee2e88d7d0cca46ca15bce9f01c10ad68a0811f0cdd0a7e1af802c853b0b24781429984b21c6c3dc42858b7a20c42e1426f8aaa097e02385ae83ff164471486fd1dba07fc2d7425d891a2ef40c784fd17e5094623780d5049b063c13c81db07de198a125c3af21d909260c78846848b1b5c0c79022846f0d8c4ed423589262e22113c5130d2d06be17781ae843f15b45c4421b99aa3ad20bdc74702f5060e0428182832b14940ca420f870236ea104c0cf183107ee0238ea683c7184c08b414382863d3a0eed1bf016507664cc81a914c905ce5b2803482e32b3c78c41578136109401a413d803e02fc055895701de244c00782ad12a6019c2868955035205c2077c0ab12ae02fc077813d12a602540ab413d8156255c07789550b1a011c4238931086a01ac2d687010c8e1a8409e839f073a0d44268845903a104f600f80bf05b2211c03980ab12ae24c421a806b02e604f45be4173803e02fc055884712ae011c498843500d6151416c887f16f604f65b2844481df02ac4ab8047017e007c3c3918d12b23a9c37d86b301de415473b835103260d8409e40ef8156077405f40ab908e02ac00f80bf01de39340ec807302e507663a38de1135505ce00f80bf015624c403580ef1c9a255448981a90b060b6459f85d908ea2c3a0b8c15110ba0012077c01f017e160c12980ef054e05c2077c9310156255400f80bf00d601cc281858304a6244c0d480ef0b7605c619c81511c360c82077d19b168502ae498801f017e1b3c423806b0a2201cc1538913128a03bc05580df12a6142457b4145854e0bda09ec035013625148488cac817f02fc4aa813d0302255c0aa80470289055624c8535205a32220a2c0bf12aa06044ab84990a6a40b44a58bbf03aa007c11d80e112b2236475386fb021a19c415d413d817e25541368953001e1ec44ab41158476045205fc0370a0624c201bc4c91252007c0f68781017e25642c9803712ae258437d86f90e0a19c46f586670d1204f44898cf915a614a4295814501c243fc75d8de3226a04ec0568170828b007c39181d8806f00dc09ec0bf1252051479a813c828b007c16e841f11b104f64ac8593063a1a0c6f585e10cbe14a423b8ba516ed00de49884c9122600dc8cd89450702361201bc13d006a026c49480bf12b2244c1718931003e164c2e284c90f021e142898953091a0d540d4814501c200dc5d08b01096a091412583d30502391c086852b08f505160468187005a40643a384b30706001436e8d730b76192455e8d74827b244c09e8931017e25642898953128a007c42986e3056a180416b885101c104f6498894506e6244c2648381043d02fe0aa8957003e1e1c05f8953092614dc64681a50a3a0814079c3af001502fe079800e809f097c1b1873908861e4201bc1451251007e0278955003e255c45980370a26254c498848d0fc61b5436f813d02e6147429480bf128905ce00f8957006e144c4a9804f12aa22cc3f186dd0c920664396893109ee15d424f817303c6090c423806b03a206840d48913054e04fc8028b491c4639b41044173827a007c4ab80370a26254c027895511661f8c36e86570a4e1cb4494824703f607542a28520827b007c4ab80370a26254c027895511661f8c36e86490e5a24c427b813d1252091c0b9413d809e007c4ab80370a2624c44a989551166083c09e878a841f078c121804f003e255c01b834b1166144c0cc872d12aa06840d48913054e2ed45a48e6d0a3208260438bca83c7007c4ab80370a26254c027895511661f8c36e86490e5a24c427b817383a604f60358846806f013c4aa801f12ae22cc36689590b2608242498f4f053a078c49481730ece) (ReplayFast.packedGroup 6 0x1bec2c28f8d05aa1b1c32e8637011e16ac2b88493010a2d940b982171dba061c2628f4f07820ed428e8f0714663a7416a854718dd085e03c807713b21e6a0fcc1f901c107f63a986c70cba194403c807d00ee01ec0c381fd04e6173c2b0845121fa0eb43dd41f98df607e437d8671150e03ba0fcc49303f1080e7a087ba82e701e403e817283f319c403c807b03f21da46c8876c83f319c4543865d0c6e01e403b87971dba27640c38f750f6507c60ca87b283d71d2c4ec875682e71dd47a0877c828b03642c381ea827f023c0b78753150e1d2a097d07f0b65023e047813f0fa1023e047812f0ec5023e0478187103a3e24047818b0289023e0478784828b01dc0a2881921921e220a2c12f103a04fc0f8408f825e207409f814503e204bc0cc807d00ee01ec40c808f178e2f447e58bc50a322f64268834b179d023e0978199027e01f403d808f0766347c7e58d15014a2a0a0a2c247103a01e403b807b03f2194c32a8e290c7609e44ec80cb044e00d2097c145101204fc3e8807900fa01dc3fd83d702e604ba0ddc46d0ef905ce0b0873c828b0514055881c828b06ec0a2807900ee038416b82030cc618ec4ec81728407080c3dc41bb837620840a2881d0b0603843d182d71eb241b422a8e40828b04f40a28203827a033c39e41c583ca3dc47a6845705ba1d4429041bb827e1f4403a80c301c20b8409f80bf15d21cf20d6c5a30599066e5d584d106962ec20bbca9f0ed104c6237807900ee27640688130828b3dcc543413f82ee207440487fb00ea01e403e807b0156066c09f80e1150e315433a818b0d961d8c3a481451041066e39e880908da01e403b80ab14fa1e8a0bec547066d05de40e81770e5e1d8a0bbc0ab003210840c5817700f201dc04d803501aa2764654863882ef02ac03c807b08e23ce462a80e082d30dbc5774167801e011c8c8813c82a30bcc66b413380262ac2080c2eb027903ee81f819a81ef213460940e798d6227a06dca2901f6040205ec48d09fa080a05dc0432019024655f8071902e36dc2034019803204f2037c1c71a99006600c80db017602f472687c7012201c4718806f184613bc25883730702351a037c18b0f52311c0e381bb15aa01bc61b40719c62036c00c80bb0f8e02440738e4d00e21e34039832306523bf42a384731c72120409940e780e201cc19783291c9a16f4630856d0b421e346bf80e70f5e45cc461813281cf21ec28485031862228a048c0711c9a160c6f7819919aa39f40bb80ed01220cbc78e87af10f6144c1dd837e812337bc0cc8177070639343a38e7d19aa03b428980e68033036c05d8e4d05b2006473e80910b7a0a7c2d083830e8e094c0b480e7838a0b3c3ea81668123144c00c80bb01b639f40168e0b1c6202f4726861301da00b480c8fdd0f8e1cbc07b87470122120417e887b09622f7456a4091835623ac06b4019803239b4444401985b23f8c39780db017600642408dfb04a631e419a401985b201c4726801902ee3e2c2db87c701ce0244099c0bd17f2435414a897106e601ac1c08b7081cf02f40388e4d01ce2dbc1c08795064614c200cc0bd00e239342c181330b3e039c83c8b6f1b3e0c8c3ca80190a6104ce0998887031e1f1c2588d4d165601ac86a41338266063c50d87c718b504ce05e8c2518464354213805881b7036405dc133077202ec24d804b163902ee099870900e20ee405e8e4d1d5211d418183db20b2107405d856f0b7a382c718854b036a14c205dc07108ea0c0c05e8e4d1d52160c3c880db0176054478e85311c6206d20a8c5831bf2168426d85bc8267416423a840d080e41d427b8dc306c60d447268071213a0f447c2830316ca0cac3d780e110c200ac74f86610db604cc44d87e10f4a38c441f413390b21e94419412586563bf2080caf7020a31fa024c36b0092085a05ece3101790396072884081ef094c0cc40bd8702393403880f710ae02f42cd88470352040414c8133141e0494039833a82670b7442b87951bc205f444b8b5305c9049607b88471c9a215c08087b90cc21b6c05e81a906a22cc44498b990086283c092813315920e34619413381b2100c0d64125986e0d8c06c4101817a393407b88570352211c06580d5110604cc080900d077a05445ef8127024a33a46668149053905466f087470f1a05ec5e9883682670e0c6fc8ffc820301c450780f70196211c06a888300e63e1405e8e4d10ae06a42d5813302020c947778e0318d205447268c77036d0b9617280e08203283c065884701aa220c039813302020ef48064133941e032c42380d5110601cc72685ab1f3a0a7404f8133036e054662e910f0c521b0c21c410181962ad455940f7941e02f4726806b05da0cb40d480730196393407b81b5036e00a4076815081ef2cfc08080f716163bbc571432d819e2442176ca0f00d602f428180711c9a01cc17681cb07060ee40da832d0352262a196c3b901b2283c19d8b43186a2c6c09e8b1d1cdd0bb603585030b062b642db898b03522b240db916f02a331dc3d740bd80e239344c78a0f112a01ac17689490fd2198436d80cf0b0611d43bd8303065a3aa419880bd00962c746e181510bb21dc4687433188ea252444a80cf06a20d8c52885092096370c47a432d88ea25248068ad515a20d441b1838b1b86294480388f48607010c01f840c85db)))) (q (q (ReplayFast.packedGroup 6 0xbc4062c7610141030e00c8286818301cc59740b980d614241cf82450d3d02ce29b8142815f239406a89408153034c465408f9f5e161c433408797c2021c0f98d2280fb2d0c5ba84d1170101ee8ba85730a4501e61568327015d01de27e8e5e808b0ac402240758886462a02dc08501c1011606c816b01ce03da008cbfb1b75000603a808f00021bec022825f0b1a206402d8cb70021016e02d808f00021bec022825f0b1e011c40091910ef1016e04780010df6011412f858f00b61d6c04780010df6011412f858f00f201ec00884190f6e200414c87788023023c00086fb0022011202dc08f00021bec022825f0b1e07ec403808f00021bec022825f0b1a0b5440c404580021bec047805b00ee16442d7850b0fca023c09f80010df601dc2c885af0a162b6c40c8499008a1c743428cf9018a14a47a8875480ef016c00086fb03f21eb202dc08f00021bec56d829e808b000437d86850cd2023c09f804500b61f2c3cb876d04b22b6c7518c671031016e00086fb0cd2023c09f807b00b6164489a8603038616ba02dc0010df6023c02d81bb0b5d016e3b4807b00f231540c38dc703c5011600086fb011e038475384f700f201ec09f808f0b16259c29480010d0a02a2008c1fb0022097a000c05b030e01140468671027e01e403b800102ee1db2000c07700b6061c0008671011e2a1c3cb85910b5e371c007829480ef0004338808f04be163c3bc8a870f6d016e02d8077008a197409f8317011e01d4059800f044d01de02280010cba023c20c81fb04be40443c9405b8002023c02d86710cba04fc03c8077153e2a1c3b4405b80b6097a022c001008a02e403e8217059a0b940b980c08173011405c875703161dd205cc1eb017201140b940b9830e011400080b9042e03060478dc701822bc43f240c19d4e023a05cc187011e1d5c3fa877503223a9c6e387f080fb000432e808f0e963b74139826f0e9d01de3b68edd0f2d016e338865d00f201ec2aa82bd04e61db2022c001011e1d8c0b38813008a20642c685af09ee08d2022c08f0ec6059c6c388128023163c4034001827a04c4338865100ee01ec543800100221d4c4a68295092607f47ba4011800204c43388011030e011414a8363001501160988001031e00463388a87011e0f94363865d0dae01e403e827904e63b74065855f0ac215543cb81f1008e0a542598df106a2173c30d84510f7500060618131000200441b18198802304c432e813f0002061c13c80cb04e61584061865100ee01ec5f7801121ea1d7a008c6c700f201f47ab4001826211d4061865d00020d940058cfd008a0eb4363865100f201f403b807b0021011623a865d06ca33f4363865100f201f403b807b18a601145f78011802225347ab875e802301e403e8f571019000609880c300020eac1ae8410800301d4098808f08ea030c3388a870d8e1b5c03c807d00ee054c2af856104b2016c0f484ab017213cc00881e306a2011c0608185000209c42598bd11752203428c82c708a62f640a38bcc830b11d403a805b03d2004403c807d032a0edc6048271198902e602d863f00ea07a401780b90b0e04fc18b808f0b5601e403b8a33175e146428d82af176e260482988190522066a02dc2590abe01d40c2863f12f202e4624802f1eea016c0f1c203011d061612c855f08ea023c03a84f3030a078c1db801100b6080e00787a683c701f403d8d1f04e230f20c2c07700f62f1c138800080b7023c023807500521bd424f818504c2068440c852900b5054e098865d04ea032c2798152832b0b145b241538cba09cc0c78812818704fc09887050d12197403a81e5093a0ae416b80750186060c0f2818704e6095c7b8815303c5060e10a818704f2032c0ca41318ce204fc18b808f00ea060c09882cf0f66030c10187f101661dd402381570fb1080e0478131001e011c0c187050d121fac3ba86c70cba023c03c807d0406061c13990670ac2173c2284203811e04fc1018ce7001d0b960c38651027e01dc03d90f4859b194409f807700f643d43ab42178ca204fc03b82e5042e3b143ab421785ca194409f80771d8a07ae166874a830718dc03c807703d6194409f807700f6060c87b877483070bac0b9c6c70cba18dc0c18173040641ac5d9821685d719c41768793150e0baa176c0790ce204fc03d8f7d05d701f403c86c71e820bac042880885d70b343b642e58d8e19c409f807900fa01ec3f88f41101a060c04288271efa1f0a16ac075196d0a7e2f28818853b13fc0d541f9811e162c0fd829c8377163c3cf413f827e023c0dd81fb03f220820ddc08f053e16442c581ba853f04fc14ec08f0b5e2b6c27b88bd10310a660c78c5483f3023c023813f0fa2463483f86b7103106ee09f808f00ea003c3d687a7196e2b6c40c413f8fa21bec0fc81bb0ce20a7424482990ce2194403b807b027e149c7a2429d8ce20a7414f81310f660b3e5438774826318dc09842cd8c6e01e403b89d8853f05bc047429d810a0a5214cd059052906ee0dd86fa844f1e9c76e878883771b1c338808f044e080c14a800f086e06ea14ac789150e1f0a101c6c70ce201e403e8173052a2a1c10141bb96ca023c02386710ca201dc03d82d9027e253429387930376209214ac6c70ce21ecc5438172844f023c0b782d500f201f44068f4116ca1fc20fcc1f9116e) (q (ReplayFast.packedGroup 6 0x2cc0c182d7010a42340bb40a389262884059897d014602dc7ba818702860c5c09e825903fe3b74343865b0cca236c33387050386139475141438146050c49281711155050e5108493016e3dd40c380a3016625f42c881ff1f9a1c7c27b81e302e2070c4f084e50ea2050a0f1c4f7117a038a05bc0a312fa078c05b81871e9e000c46d40b7944202dc0b8892510da38b20f1c0a3016625f4510813d03fe288c38f8cf911b614a40e180030285028e0518a2112fa164427b85af0df61974835813c81472884051897d027a077624984c3030e423471640a3816625f42498f75030e028c5c484f70a1a3f344928937126a3f5482c891881473dd40c3897d1b0e2e2427b8fcd014624d205bc8ed016d070e0b881dc80a716ac05980530386067629b8fd90a2a01ba029c1c300a615044748f6d033a3bdc8ca419d825e014e0f181c30a82067402941e383c615040ce81c3232e079c18841e3801e254c0d2800f03561f5c2a184f70b661bec338865d038638ac0f1919703aa3d2c78241e38452242a0f0c44117c5070e01a85a703c2003c0d281c3013616942c4856d03c60f5405985b10df61be436386670a6e14741d0844b08ee3bac16e80bf14be1bc44ca41e3816607a452b41e1827a0784059c53700221c8c0088003016507862cf8a6103c2167c2d28a6503c628dc0f4c56d0691078e3f085cb04b907862cf85a71331070e2cf908c810f2f8404381ef17c906960d2817100220692024d019009106960e181a504a632820e1c1c303c2003c17781ab001e1d9409e8a2711fe26542d686fb0cba41aa0f0c1a50b56011c8a48b3d03321cb46a741c3834a070c29d91308387463433682f1034a07d449f41bb88762e5a0d2c4a30b4a069429d866d05e21d8407241a5a31a128a079c65d0201039663c85ec81c7140428588dc81471e7475f8ada80fb11f403e408f8a26023c00c8284811f216c28980e306be03942dc91bf0f9e131c2608cd50ae6023c051843c81cb144c2df821f2131038e03c80e3000615b47c340e3800605c41428b89087901e62498003171101d61d781cc80df15342f687fd0bd500ee15b813c800700ec16b80030a723c4201dc5850a8a038a001c003097638742a2851e800f151401d400380de125c00180070a2614342a580430422110c8468fcb0fb501be005854b0972000c3fc8513000e4234221850d155e1f6a003c51315c9000e289850d077a13142b9886500ea0ef400183bf076613142b98e6d0a2605c42a58443039a117c00382b1099d001e846897116f201bc6d14003834a001c03f8002800f144c0b881a5055603cc58e908d0a1a05ec87280430015000e28980f3163a42340b882ab0a1a39b4001809f036e4392001c2ab18720364001800700f203920d2c54b0a8a0afc01d417182e2151416c858501c5066e21e8018832b0644031419384aa1532079c5130885004600883630022323424991bf098a3b240259041032608cc0f3856f0621004689980f30e1e065429b8c8d092600442b8819b098a3edc37385f083370ebc8994195a37e14dc657843a80230c048df8537195e0aac6468cb71bc20014899834b032a29948468010832b46fc29b8caf211a32348df8cb706023784899834b0a6e16ac15580051b7637242688006832732340d28fb70be20b6a097c12f0b0a12442d482650af206541b4830b03261ce20cac36920fe04bc2c284910b5209942bc813d00be2fc416b830b03262e3482a8419068e06140bb4193832607820c2c04702ad05de24085ab0876026c50789711446316c08785de825f3b4c1b48e77032612445f8812f027a017c37d865d1d3e31f42c285a90d66011c2d5827304f2158412b87b5171a26ec65b850d20aa248c21d848106a2376c1f490d2825f0da409e805f0df619742488f75030e14942c285a903261ce483b857880bf011c09740018002017a0b9c0010439056e0008ff082a7000430e41479156229c71088c6828336d450b8dbe81ef0b240b3872481cf0d9425540938126280206bc0d50e5609da031c5270c7900ce01980e701ae447c3f3403381ce035c50a84a101ee018c27d8141124e22c40cc855104fa1b7412386491a5e074c5cf803322f9050606b855100c628540a084a1033203dc0738381028e13ec0a9842b00d608944f4415390de223c12383731a51051e50a80f701ae1b342a8806302820e04250819901ce2e7c0a981471a8d054e06b84a10d9a06642a88b9f142a03dc03181410702039c2dd8d35028f0dcc12389e882831b3406b8141107216ec06b85510942066450a806b00e62c820a0c0d711de15442508199142a20e403582c11656239405dc03f0175018e07b894f0282039c06b8a15094227dc47e81910332089412380631a5e348c2dd8b9f006622d20a0c509142903de07b84830d7503de07b83770d7503de04f80e70b3e03dc18483051a5503de50a850901ae15442508199102a039c71c83810a8a33846978d4b1a820c644fb837313d1039e06b8a15094200640cc855101ce142407b8097102a0bec3f383370b760a9c039919b231234ba07bc0d7095e0504417887c81cf176c33680e70d9d035e07b87f701ae14fc050813f902a0bec76b40f78b3e202c07b85371e92056c7914131913205844f940f78142167c863830705bd0106736804081cf0a9c52e82fb05f2) (ReplayFast.packedGroup 6 0x6c52b80e104ca063c13c86630cba18ec342831d1d7a0b7447d900100b6042c09640338092023c01940638092023c03180338066295a031c99300b204c452e8057193e4354233405780b227ca024c05913e6296c100813d00b200b40368a5d016614dc52b806300ae141402f8ff901c21bec16e865d0ce20122036ca5b005a080403685b108522912036c13d14b601bc03b84931eea061c250802d0df61be43828dff0cba1af434480e11dba09cc0c189930abe158447d8a4500da10a42698e4f0bba425203bc02d027a295c03181670a0a017c47d86fb0e0a37fc36b868901c2079413282d7047638bc168900b180229646f48187091a0334028406f806a19cc522405b800e407a02cc05900b6296c02f806f11f604f437d865d008e00b4879815720b20382037c05b14b6069452e8171027a295c44c80cf18e901b652c812f14ad016e0cd813d00b20a9c00c808f0d9e1fcc44c8481005a033c0368a1b00d6063c02d803f0e122c82036c02d18a20ffc200803f0ef636cc5af83891b79016e0398acc80b3016452d805b00c7003c52b405b80b6016452d405b827a06940b88a5d00b2124c02d905906c61b1452a8b4b12d1016e01687d71ec61bec359805b09ee018c12c8fcd031602ba031d1651305016e01687d71e3207741a883f11305016601680190842291405589931132033c3f480df0cc618b4035810680af2ecc020c001006f003c4ca400184f6003c4fc804100020a7401b80011fb214dc020829d00a62bf406580570ab201bc1d7856f00a1015e02084c90945012615a8eb0800309ec00780010082132402b86fb0cba01244af40578b2228642d74041800209ec0078a63008213dc13d80b504f6003c52f404184f6003c2c885af0df6197402080570fd2228a02bc15504f6164400785af0df6197400080498fd22292020c27b0002003c4af85e512b5000600084f70b56125413d88bc8003000417185910b5e0c3c82386f90e0a199c344831b04420f3c1718e3b027600ee056852f0d021b440a9815b00ae09fa000c27b0076003c2c885af0e0a1a2437c86670e021b84171830f0a56411c4078e3b063605840af80011cea06a44f7827f0abe098c17384d6807713fc016400780e646e4003820b14f1001e020800704160df45514007808200b41ca820b155a151401d820b0b0e16142e98d1d0aca15a477b800703990106024802d04160102024c5830b0e2b142c385850ba63474016838f034e00ec2e98569155a0ebc0e685450aca001e07280070f3100ee2e985850aca160c2c3856900da00b403b820b007601041d783bd08be42345538aa914fe0f2c1c78341172e15142f58a1b079a059c37f860f0d160e92020c24f07260e34550403b8076082c016806d06fa01048dc8ee703822a52020c059008100ee105802d00da00ec2c285d50b0e2a6c1c6839700c62a6454e834311162a24024805a80ef160c2c3820b211a2aaa036c5830b0e46e421f8a7880c700ec53a8393152d016e01685870fae237a02cc39707262a92020caa3072a2ab201dc5850b06152c02085492012125401d40419dee46041c0403b8b06161c2a581ba805b00ec0168181143d00b603b8a230076018c016808f05b2094c6e1804100b6184c3fb826b030e132402c806d125e26c474f84750cb6177c7d7866710a225ec1538cb5000a1ad461f406d80761cbc03140598076018c016808f0fee09ac02d8187007600642108dc30156038423a825b01ae0162016c05b005a277a02dc4c900c6016c4ef803b011e00646e182d904a626ac0208fcb0585016e02d813d0076023c50e8063031e0c5c43d816b0c32337c3e38b65019e0b5c00d80e080b700ec0478a1d09fa04f40c7803b062e21ec0b5861919c216ec66c402d8076023c18b84c90c2600b402d80b704f606a43a3806c80b700ec0478a1d062e018c02d84c90bae0b5c1068205141e0e0c03d80e105c2061c24685930dee096c57c8bf7021617f432d852902ba37ac2788cab0cbe012c20a81b880f724644468b93125e0eb403d40b792fa00ec0478a1d091a164c031803b011e061c309803b0b062d9471e8a15006a00ec04788bf062e044c1ea80bf01aa09e432d85f909e2095c0708f71083e0bfc08b4063816e287403188ab00b6044c05e406380b6044c05b8a1d031e13f403188da816f023c01d40778076023c0d5405b9262173c01d805b011e287405b8077031e1b743328ac104f102de01d808f143a096c051c5cf00ee063c3c1405b80b611a401d85831eb20214064405b926200ec0478a1d0fc61b74332818d21e609e4560803b011e28743f186dd0cae1a24234803b1e7204ac236808513b9013e292804e807700ec50e8a21001e00ec510805b014602dc0a188db1442017c382813d13be1f4c070826505ae0214507810f1429050e5108a71143902de01d82828147028c16c8a210076287402f86fb022604f44718b6500b1028e510803b0356287402d816f00be1bec32e80470ace051a02dc167143900ee51080a300be1bec32e803b027a062c13c80b31442017c37d865d21e6016c510805f0df6197487980e11442017c37d87050d121b1c45b8a1515d6277c75e8a0f12e2047c318403b827a236c51080a300be1bec32e84930006130c0c3803b0006028c2498a2100be1bec32e84c3030e09cc12b82790196))) (q (q (ReplayFast.packedGroup 6 0x382074c199169101166c6804501c726d402dc02d01661114846807300b603640358ad48003000453040df80020762022c001008902ce000889e812b0004532409380021aba02fc00107510176000895680b7000442640538002417a023c00120b901060008a4c807300044fe40318002240a013c00114d1007e27d802c801f0f6400d40018002007c0018001003e05c4016850b000208d43eb85ab03c1000601385ab001e00042d3819c801f016c018800f136a007a007c031027a017c37d86b30cba02540078039137e221c3374039801e1c6489589c480630104023800f006200e44fc805f027a37fc0704039827a003c4eb8a530eb22292018c00f14c6010400f841f05ba0b5c13281e500be1c1434486f91bd6003c0138d1b044604a42948b850426090c18d89ed01260714055401f803e00c40cc80530072062c00785ab01b2221c13c8c1d0cca0ab4382805e807300e4029c031001e037c37d865d00a6017450888ce80bb16ac0138515092a00b4007905900e60ac40eb883c80a700c40cc80df0df619742d580270a2a1254007818b21e634f413c805320b20ac2029c0cb138e00b41c189d51a960dcc4e240318062062c02d805f0df6197413c80cb0b5600b411b8184806300c4013802d0166279437d86f90d8e37ac35e803906c63dec08940398b5601748b280348063038c013c031004e0002018c05f0df619c40188265177e075429a8b33003604f46c180e0806312642d480af00be1bec3638027001e00e44d7803100360f448c083a117ea112a01cc4990b5202bc1e8805f0df61b1c013800f00a6026c29a918116660e8400d8a1b089500c6013800f08ee2c5c50d4027893239dc2868bbf02b20454764402197de006a007c5ab001e017c37d86b3005a00c401380850036008401c402780623634013403189420424007805f0df6197457c8030818f0b5c132808503ca1f7c7b8403181de003a013c167004e063c07b816f001e0e6407b800f01fa05bc08b88ad018e006c016802700be1be435e8563047200c2063c0470b560eb430d86111176031c1ec9181022200a4134856d084245a444e80e91e6e328a08bc00f004e03f42e2805f0df6305c2568a6b115d009e07b816f0942003c0cc805f0df61b5c02385ab025a22a40138573091612642598351022e012445641178c36014428a801b1d363622013c0f702de04b445484a1001e066407e80470b5604bc23a88bb022e006c74d810d1982331c05e803f0a2a1384013412f825a22b4024800f00be1bec35986d7008e12dc25985cf0aba3e041f4411781ee05bc45480fd001e017c37d86c70dae011c45d801b08da043408b8351096615742268479115d045e0168475081a22bc2108116825b03dc0b7800f00be1bec32e82b681fb03dc007805f0df619740d284a102ce05bc46880fd1d3e22e2095c45f0035048e398801a81ef128407b800f00be1c1434487030c5a1bec32e816711a620ec18f802d086a2d8400f41178df21af46f586fb0d8e41c423c8117045a3952089c90505d2006c0898e550bce08b482688f1022f0f5c20d8e4f02d2418a089c01b218a2412062c5bb0b3e42d40898b6f20f244b417d80c4822716ec85a8795011e0c543f387430332122409f84828173023c52f4069884600b2032c0b9005a14241a882450c8a03d4021818f00d20194089812280d304dc08b8c8480cb063c250802d0a120d440218b2106fa34d41c68d39077a2f2c03480650e8202e4093904b183a188c2008c95078a0d1469b41238a8a34fa08bc13b027204d469d8d31198202047ce82970ffa2d22089c2210456073a05cc02d0a120d4412286fb01be010c0c78113017201ac2108b09022e3192089c37d005a14241a882450df6037c07a8043031e227c0898b0919b233742dd838d19bd044e07a8113005a14241a882450df6037c44f8117803205aa089c043088610f41fa8165021f16d42dd809f0a961b3c083c09d169103d60c78043005a142469e8b2f00d603d46a7810719c2110c21e83af16ca1aac1958d51133e048c86a4107831e00b428480f51a9e12841de8bd70e76049c61340f5808600b4284818f06fa45e2078cdb31b5e112466840e5811e066206fc05f00b5001e00380f481af001c252409d800e0272066c0070ddd03260039152817f001c35140bd800e3c7205bc0071fe902d60038178815f001c2bc40ad851203c2055c0070bb101ee38a80eb07ba102a03cc02d05ee050203bccb9070101b6239801a80b7000403680530b56124c03b81710006070c260826d05560c3402d8df91b5610cc6df407780ee01b401684f702ae007a03bc00104963c62036c00100ee143403684931eea37bc1c184bf0b5639f401682ad0886133a03bc235000101b603c800080c70a4c0fa4001801e000201bc007207e3a5a000c0370002265201bc02d027a00dc00791a5034a01b437d865d110e458c031406f800e3e3201bc00f027a37cc01b8a0b001e01bc00d8df3034a01b437c86bd1136298c4b78a48806f301c01b406f801e04f40d28df300da1bec32e806f0cde301c042896c80df0f6423880cb2292101a036cf630f89018e49e87b9130d016e0168503005a142c5324059870637e42a7405784b20b8c2fe404986aa00b2019c0071eb1006e09e889900b204c40198a5d0092018c02b808f019e) (ReplayFast.packedGroup 6 0x235203ac4a900e9031e00c82a8818700644f540bd803205aa05bc12f006902d600085a10002006418684f70b6e00140a587cd07c62eec09e40a98002108407d84f70b7603f458a802d19e5026600080191142293c039806b0302299c1c0916b02d6046c589405988ea016204ac043007e0082049c0c30001023606386130119019e1c0803680c7012412640379a6a34cc0168b20803300040cd89b50002024c00c80670b760a9c01b837d0132018c04a809f02b502560008067003200dc15385bb01260df404c80630b720fd405b80950141024e4da8092812b000401b80970032019c02185bb0b720ff41fa8efd012a0ca40e4409599aa02d464d40938002019c1538019006e010c2dd85b907fa0fd41b18199017a03240e44067936a019c047c6cf0001019e00080370032010c00483f5011e066403385b50a96024c19b80071691024e0008019006e010c1fa8c77020d019e0cc872d1a7900de039800100ce006401b85bb0a22024c63b808f0a9611d46e18051033244940cf81b71691024e0008019006e16ec19c80950002024c00c80370b760ce4033802100220b2c047854b22b23f4403d8b0d005601b469d40938002006401b85bb0a22152c19b885d01250256072800080cf000400c806718ee00dc1ff83f702660ee46e180a10dd2043a033c001006e14441dc8067036a024e00080190b76023c2a5833901d1019e0008019006e16ec099854b02a24564050403780e6000400c8d79006e15b42d085b900ce024c2eb84c1064206640df409380ba01e201bc001003216fc5b2832b0bae35e404982f701f60ca416c8011011e15340cc872d006e1d0c11f80b70362003c1fb8017059601b431f8c25024e2f5201bc0371b31024e754909d081500de01b8131026a2c9a027c04f01e101de06980a9024101d62538ba280db4054450405f96aa36a40a0813f1b4e37e46d2405b80d62d62029cb551a62071c6c5404f845e00b407c404b9a9235340a080731659011e3968c72808b38c40004041811e000201cc0011c6200042b785bd0072000400b85730ade00640b580110b82051406187af051a2b5c3bb8475081a0ef4020811d03450106000801913d6038409e89f1149d00e6000856f003205ac06185c1007200cc3bb83f9051a1eba01cc00100220064255857308ea039c20680cb009615142a5816d0a3e07543ed811d01c204f44f58a4f05c2246a018c10d160a1c1a000c0310002013c02d40318062000402d836300d900c6084800100b6176c6c382cb00a60254018811b008100c6000805b012608d403b82b11b79009e170870a800301140208031027a004401380530b8e011c02f80010afa149c3798e2920621afc0c8819502ae09cc0949034804f0044013805b0072363409e800f008e11d400085c500b61b640184039827a004401380e1012601d4170803880eb01d42ca804080eb016c0a9810b228219dc390865f08ee030202fc011024a17142e3807500bd04960a38045008e000409e8195006101160228155027a0044092805a82ab0044013804505c2024c01c4045808a03820a9c05b001e11d40888112824b055437b810d01c5024e00881250126016c6c380010a4e366c8c083a10222011c02080530c99049602d89b50061038e23a800f0222057a060c1110165024e071809304360302049c09315ca016a060c05b0126030427940ff82361cda060c05b0126030425f89da8183024c34b805a8167003c0ac409380b626d40cc80930166145424a806b018101b6088849300da03fc26240f99b7a334c2248db8817f292c23c8a6680eb04448c0406f831e074a01bccdb164a03e4643400982a6023c004803707ea0ff40088074806f054c718805c80130df427b815300ba002423a816b024a1cfa004c47500120ef40a9805d0b42057400c8dc307ea100401b872d0e1900260a9836509ee01742d0800902ba006439f8d7907ea0ff404c80bf0c260ebc03780bd1e62027c05b874282bb13dc0a9805d0b4200442de907507fa0ebc0ae815f82260bd40ac415d82a613dc02e85a10b7a05ac2008011026e0b2c3928b67027a082444d415b8a7a02820acc08b0255055e2be82ba82ab00040c7813c82a70d8c0a3c1370001017609c813700b9050e007808b080d014e0298026805b0e240164141871a00b209fc393005901ae035802c8273140c01641378a1200b209ac387005904c61ca802c825f10c4016412d870a00b2094c39100590476215802c82370dcc0164117888e047208ac4470235006e230801a8227119400d4111875a006a05cc4570035022e238801a810b16542f1405d81720252003c85d047a001a023c05d008e026c1b18f7a80bb011c04280010136011c2e7808b00ba00b4284818f0e8a1892084c011004d02c65cf8d35183a321466c8d3b079602c420b81728023004418381091fb20c42084c5a7002103f667a85bb1a0503ee0d7802c818b01fc0418fdd0421000e00182128023031400881890a8a35da062c0110b3e16fc15480110b3e055400c80fb01fa03142df40fd8022167c0c480fd05f6120c63840fd803216ec2cf8e39171e05f207dc19b0021037e05a80fa802305540bf801101c60aac0aa80df000900460aa8095002214dc0cc809301fa15b428e834b092a14546a58d1909a2355207ec01102aa067207bc13d0fba)) (q (ReplayFast.packedGroup 6 0x9c073401b8002006c1ee81148037008c23a80708003022c00780010046006400d81190225006e045800f00463652000c00f002e01cc04c8021026a048c56b801b01860004073806b170d000609b805d01f200047d0401b8246042c07082e101ee032c00d4021801e022c77b802101650066045800f0046205c00c81428057041c0008499015d008677b81cc803702cc1d78020803336dc091400d831e2f9c1718003177a063c140865b00ae325c1e786670276088401d40038006006401480230125000e00c84f7099214a4001804f008201cc0cc800d0036211c015805500a62c9c0d0811b025a07443228245112501560cc813f0282350c2a58df51f960ebc290401b8a521324001804f001a01040cc811d02ea01540818105027e05046108d4319ba006c2ab40558032000c0278041023a05d429484c9001a0664039802300a600bc01b8b2318e617746fd8b2c809f000c00c8023099214a4027804100e600ac0cc8b2b00aa00346a340558046132429484d1023600b468b8d451f96081c1de8d2d03ee20da027c003003214a403980410332008c0358b2b0992003402a8174800714a400c8003009e016c061805f10520acc079868480bf033c09e404f80e6016c01184c9009d000e29484c90032016c001802300e6013e1c0806b00a9000e00180411491000e294801900b6008c27b800301123d4448e805f009e26e423a83030071000e294801900b6008c27b8573000614840f2805f891a019448e805f03b626e40658f02800715d42b9805b00460e8428d8065000624747b88033021602e423a80b70d6224e2032c04106a201243c8808d1371000e01184f700be000c23a840701962eea001cb8509ee26e416b806b048a000c322824300dd017e0698bba80b7010402f80e104ca3dc401981e500b6042c23a852111061f1c1d080b911260124358405f908e0104011805f0a3e14842b9848b00ca224c120835100921e44441406584b60194170870b022101961d0858101d2028c042811080bf010407381d5108e3aac124889a80b7099420f8f7103ca00cc16e810b0a4211a475280b880ab046c08e8b7080a72c6c2688b26809f123402480d303b5006600b852900e613240068139026a006403e8b7f005e17745b44019827214a4264800d00d6014c294854d0082066401580190462013a029c0170bb604d429484c9001a041c0868b85113a360421e806d0181013e68c84d11a9500060568000807b055c0004037851e0002017c28b000100a6084800080473adc000401d851a000200dc00108ea1dc40554017818e000200acb0919be04fc66d4007800e036404d8041000207b406380ef0e5a02f40f68199150230340a285270f1d001e02a815509de010444384fd105a1234093845a800300440478000800b030c0b08890800300040838007087a005400b83f5000a025c04f809d06ba0d940178b73054100160028001002e001c21e83f5020e01cc25083fd01be0074055873b01e22c341d7801a803b0194423401b800205442a280eb0046148405081df03ce048200bc007070201cc21e801b15ae029c091804f002e0ec403d4017800201cc00383810036029c56b843d0246013c00b8151000a128408383b101be043a00dc00100364404724814a803700040398107002e0334132800702a210f400284a1003a022c010801b01be043c06e401d802e005400081510a961514003838100e610f40028107003a02746c9803d017d00760008107019a099413484a1013e045c5b28475009e037c1d98037003a2abc3d5829a803b12843964017802a00042b9816d01ad005600081510a8a041c00b802904ce3cb47e58caa800b010444d8007087a0004083800505964404007809d1c920cca002c007087a297c0028a49023602c405980950696016a002c07300d62d7a000c0011e36023c02080ed22da184c1078041000203b43098015011e45b46e2400180e6023c003805f017a010400083b9039610041ff8709036a0e0c0548067000a01740ac81bd029a01e2000c0410022017c05e8b0d0002061c0cc8d8d108e038400e80fd0dee313408f8cf0800300045a4854b037d000600380bd161a211c0208011011e10840af885d0f1a06dc8b3874700a6086488081532332063c000408781aa245202fc43d000d01560a380d10069001e0b28006807b001402a803d09a2363a003c07302c601141c0815d01ca15bc09883bb075e0734095800701622d7c0a08dbc800f01140928163070205741dd80e50ade04c43e3840701960ef41a881070082001c3a38199006602d2003c0c302622d247e5800702f6021c02f88c105c623e20b1c04502c605962a5812482c703940838073220e1d1c5ae415f8f4206d20aec15d16b204fc6d6415d825a05045ab415b833200ac0ad404b80820664008806d0056012a0adcdf50fb605040968b24816311e404c4059808a0162000c0b10001043e0878000803300640c94159803214ca0abc1ad0001029600c80a482ab0604000415380321f220a8d0210001052e2968000828f0064435414580321c9209ac7330001007600c801c826337f40004129a0ea0002092c5c30001048600c82da821b16f400041098b6e0002083c5a3000103f600c830c81f300644fc40f18032058a074c01910e5039e00c887081cb170400040c98032) (ReplayFast.packedGroup 5 0x8200040028035027a000c00380090016226a004c421025e011445140058002001c0aa8035009200142108023017a000404d8003006a04f427780d902b215fc03a8c1a800b0004008809b001200040838003006a001409e4009821a13dc0044005800a0c4c00680868013000404d8003006a012409e84ef0499001e000813d006a03e4024813704a1000e0008003006a002409e804108de03a4097806b028a01da001c001000600440208035001204f400988a4800700040208035027a035423780090006197435982750ac200541f540038006164c38e85e105c2001c264800f002d005609780691125003e16e800f01c1001e0008009027a010401a8007019220f4009c12f001701ac00540078002001a004c009027a035409e84fd091a01240ed400f85ae00f2005c46f02c201da004c0010069001609b806280030554000800b007e010c0284001870200540078011059602f40008ad7002600140048d0d00da006c06d40158702003c00882cb017a00040098005075e00246868d07089232ea002c00f00220b2c0208001000a05640a280b10236007c6ea40138022010400780bd000200ac07d8159003e0512007c01101c5002e05e80010ade04341f9800f0252004403982f70082009c01540018002008c02c4001817a0094000801704ca00840118013003a00dc56b8e191da20b4c800804d014a002c0ad87db023a00140ba8014802700a40128011090e004c1ee8eb500320004010802308ea010401980470095004e0008023002611d420283af014215142e64029804a0ee4000801704ca00a4011809f05fe0a9402281b2804b008401184750002050c016802f02922b5c04887af004900be05e802308ea1034000801704ca00b417f90011cd60184010802f006e0a8a017c001002e0bfc04f826500520a940aa814e805b008c23a840707ba050c0088021000203ac07887af05960096019804a8027000400b802101020094041801300fe025c1859037032e04cc078802f0545008601180ba80030044000401b8046100400489a48003000400b810700360b2c09e8073004202f423a869705ee009c015812901be00b46708d0d016239ba016c0f5028900ae16580fb000a02c46ea8dd1005a2dfa013c073001203ec09b81448043005c083801b0132043400080cb08020fdc080865b0d7a009c05e8020804f005c083801b021a0ffc17b402180e603ec083810d0842001401580b10b2a03fc0ac401b800201cc01184750036009c20388170196386407080990202198c31d80310041009e0118475000201cc020854b0156048407080990042031401c40219122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25463 : (runProg 6 (evenMask 217) (s25463,get4 s25463 0) p25463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4599 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z5642,Z1103,Z1103⟩,⟨Z2177,Z7054,Z2177,Z2177⟩,Z3339⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4848 u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),Z6115,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z7202,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3613⟩,⟨⟨Z559,(R (R Z5293 u48 48) u112 112),Z559,Z559⟩,⟨Z1592,Z6770,Z1592,Z1592⟩,⟨(R u20 Z2675 20),Z7466,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5453 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6883,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7630,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4285 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4671 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5691 u48 48) u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z7088,Z2242,Z2242⟩,Z3424⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R Z4888 u48 48) u76 76) u112 112),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1391,Z6602,Z1391,Z1391⟩,⟨Z2560,(R Z7250 u28 28),Z2560,Z2560⟩,Z3656⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1635,(R Z6796 u28 28),Z1635,Z1635⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7508,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3886⟩,⟨⟨Z917,Z5502,Z917,Z917⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7716,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4784 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R (R Z5773 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7120,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R Z5213 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z6728,Z1476,Z1476⟩,⟨(R Z2607 u118 118),(R Z7310 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3725⟩,⟨⟨(R u7 Z720 7),(R Z5380 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6815,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2862 117),Z7537,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u20 Z976 20),Z5550,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1968 102),Z6939,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3120 u128 128),(R Z7753 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4818 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5841 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u125 125),Z7172,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568⟩,⟨⟨Z514,(R Z5257 u100 100),Z514,Z514⟩,⟨Z1557,Z6750,Z1557,Z1557⟩,⟨Z2646,Z7409,Z2646,Z2646⟩,Z3789⟩,⟨⟨(R u14 Z770 14),(R Z5411 u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1746,(R Z6846 u28 28),Z1746,Z1746⟩,⟨(R u57 Z2947 57),(R Z7588 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4224⟩,⟨⟨Z1054,(R Z5597 u100 100),Z1054,Z1054⟩,⟨(R u121 Z2128 121),(R Z6972 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3233 u64 64),(R (R (R Z4488 u48 48) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4623 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,(R Z5666 u100 100),Z1113,Z1113⟩,⟨Z2186,Z7062,Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u14 Z261 14),(R Z4863 u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1369,Z6358,Z1369,Z1369⟩,⟨(R (R Z2453 u103 103) u107 107),Z7211,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3619⟩,⟨⟨(R Z572 u28 28),Z5302,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1598,Z6779,Z1598,Z1598⟩,⟨(R u20 Z2682 20),Z7483,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3868⟩,⟨⟨Z873,Z5468,Z873,Z873⟩,⟨Z1822,Z6887,Z1822,Z1822⟩,⟨Z3018,(R Z7650 u28 28),Z3018,Z3018⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z5700 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,Z7094,Z2250,Z2250⟩,Z3430⟩,⟨⟨(R u7 Z339 7),(R Z5194 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6658,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2573,Z7270,Z2573,Z2573⟩,Z3665⟩,⟨⟨(R u14 Z665 14),(R (R (R Z5345 u48 48) u90 90) u112 112),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1643,Z6800,Z1643,Z1643⟩,⟨Z2825,Z7515,Z2825,Z2825⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u20 Z926 20),(R (R Z5514 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1902 102),Z6918,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3059 121),(R Z7737 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4793 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1194 20),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2310,Z7126,Z2310,Z2310⟩,Z3515⟩,⟨⟨Z436,Z5225,Z436,Z436⟩,⟨Z1490,Z6735,Z1490,Z1490⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R (R Z5385 u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6829 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7549,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u20 Z983 20),(R (R Z5559 u48 48) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1993 7),Z6948,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4416⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4826 u76 76) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1277 121),(R (R Z5852 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z7179,Z2348,Z2348⟩,Z3574⟩,⟨⟨Z531,Z5271,Z531,Z531⟩,⟨Z1579,(R Z6754 u28 28),Z1579,Z1579⟩,⟨Z2658,Z7419,Z2658,Z2658⟩,Z3825⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),Z5423,(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1758,Z6854,Z1758,Z1758⟩,⟨(R u121 Z2952 121),(R Z7593 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z5617 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2157,Z6988,Z2157,Z2157⟩,Z3257,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4650 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1125 u118 118),(R (R Z5674 u100 100) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2196,Z7071,Z2196,Z2196⟩,Z3378⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,Z6398,Z1376,Z1376⟩,⟨(R u121 Z2535 121),Z7219,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨Z641,(R (R Z5318 u90 90) u107 107),Z641,Z641⟩,⟨Z1603,Z6785,Z1603,Z1603⟩,⟨(R u120 Z2697 120),(R Z7491 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3876⟩,⟨⟨Z882,(R Z5480 u107 107),Z882,Z882⟩,⟨Z1832,(R Z6891 u28 28),Z1832,Z1832⟩,⟨(R u57 Z3022 57),(R Z7693 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4768 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R Z5756 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,Z7099,Z2257,Z2257⟩,Z3446⟩,⟨⟨(R u1 Z389 1),(R Z5200 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6714,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2582,Z7294,Z2582,Z2582⟩,Z3707⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1654 u128 128),Z6806,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7522 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z964 u84 84),(R Z5524 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6925,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7744 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4799 u76 76),Z88,Z88⟩,⟨(R u120 Z1217 120),(R Z5802 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2320,(R Z7134 u28 28),Z2320,Z2320⟩,Z3528⟩,⟨⟨(R u14 Z453 14),Z5234,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1498 u125 125),Z6741,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2632,(R Z7354 u28 28),Z2632,Z2632⟩,Z3756⟩,⟨⟨(R u71 Z742 71),(R Z5396 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z6835,Z1712,Z1712⟩,⟨(R u57 Z2939 57),Z7564,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4196⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5570 u48 48) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2083,Z6953,Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7815,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4443 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z4831 u48 48) u76 76) u112 112),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1296,Z5939,Z1296,Z1296⟩,⟨(R u126 Z2380 126),Z7186,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1583,Z6758,Z1583,Z1583⟩,⟨Z2663,(R Z7444 u28 28),Z2663,Z2663⟩,Z3837⟩,⟨⟨(R u1 Z823 1),(R Z5431 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z6865,Z1770,Z1770⟩,⟨(R u121 Z2957 121),Z7603,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4264 u90 90)⟩,⟨⟨Z1079,(R Z5624 u107 107),Z1079,Z1079⟩,⟨Z2162,Z7040,Z2162,Z2162⟩,(R (R Z3261 u125 125) u128 128),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4655 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5682 u100 100),Z1129,Z1129⟩,⟨Z2209,Z7079,Z2209,Z2209⟩,Z3386⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,Z6506,Z1385,Z1385⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7240,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩,⟨⟨(R Z649 u78 78),(R (R Z5328 u90 90) u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1614,Z6791,Z1614,Z1614⟩,⟨(R u117 Z2761 117),Z7499,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3880⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5492 u48 48) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u40 40),Z6895,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z3032 57),Z7705,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4776 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1169 71),Z5767,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2265 u48 48),Z7105,(R Z2265 u48 48),(R Z2265 u48 48)⟩,Z3454⟩,⟨⟨(R u65 Z418 65),(R Z5207 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z6721 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2589,Z7303,Z2589,Z2589⟩,Z3713⟩,⟨⟨(R u7 Z713 7),(R (R Z5373 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),Z6810,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7527 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R Z4020 u76 76)⟩,⟨⟨Z969,(R Z5542 u107 107),Z969,Z969⟩,⟨(R u102 Z1959 102),Z6932,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3107,(R Z7748 u28 28),Z3107,Z3107⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5818 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z7161,Z2332,Z2332⟩,Z3550⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5250 u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z6746,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2638,(R Z7401 u28 28),Z2638,Z2638⟩,Z3778⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u38 38),(R Z6841 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2943 57),(R Z7578 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4216⟩,⟨⟨(R Z1046 u53 53),Z5580,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2115 121),Z6958,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7838,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4839 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6014,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,Z7194,Z2413,Z2413⟩,Z3608⟩,⟨⟨Z551,(R Z5284 u107 107),Z551,Z551⟩,⟨Z1588,Z6764,Z1588,Z1588⟩,⟨Z2668,(R Z7450 u28 28),Z2668,Z2668⟩,Z3858⟩,⟨⟨(R u65 Z847 65),Z5438,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z6878,Z1790,Z1790⟩,⟨(R (R u121 Z2964 121) u125 125),Z7615,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5632 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2169,Z7044,Z2169,Z2169⟩,Z3327,(R (R (R Z4594 u48 48) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4602 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z5646,Z1105,Z1105⟩,⟨Z2180,Z7055,Z2180,Z2180⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),Z6138,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7204,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3614⟩,⟨⟨Z561,(R (R Z5296 u48 48) u112 112),Z561,Z561⟩,⟨Z1594,Z6772,Z1594,Z1594⟩,⟨(R u20 Z2676 20),Z7470,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3863⟩,⟨⟨(R u65 Z856 65),Z5465,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6884,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7631,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4286 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4676,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5692 u48 48) u100 100) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,Z7091,Z2244,Z2244⟩,Z3425⟩,⟨⟨(R u7 Z335 7),(R Z4889 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z6614,Z1392,Z1392⟩,⟨Z2566,(R Z7254 u28 28),Z2566,Z2566⟩,Z3658⟩,⟨⟨(R u14 Z656 14),(R Z5339 u90 90),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1637,Z6797,Z1637,Z1637⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7512 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u20 Z918 20),(R Z5509 u100 100),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1893 u38 38),Z6903,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3048 121),Z7727,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4343 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5782,Z1182,Z1182⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z7121,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3508⟩,⟨⟨(R u65 Z428 65),(R (R Z5215 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1478,Z6731,Z1478,Z1478⟩,⟨(R Z2608 u118 118),Z7313,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3732⟩,⟨⟨(R u7 Z722 7),(R Z5381 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6816,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2866 117),Z7539,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6942,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3123 u128 128),(R Z7757 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4399⟩⟩,⟨⟨⟨Z141,(R (R (R Z4819 u48 48) u76 76) u112 112),Z141,Z141⟩,⟨(R u57 Z1251 57),(R (R Z5842 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2345 u125 125),Z7174,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3569⟩,⟨⟨Z515,(R Z5268 u107 107),Z515,Z515⟩,⟨Z1560,Z6751,Z1560,Z1560⟩,⟨Z2647,Z7410,Z2647,Z2647⟩,Z3792⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R Z5419 u100 100),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R u102 Z1755 102),(R Z6847 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2948 57),(R Z7589 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5610 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2131 u107 107),Z6978,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3234 u64 64),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4624 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,(R Z5667 u100 100),Z1116,Z1116⟩,⟨Z2187,Z7064,Z2187,Z2187⟩,Z3355⟩,⟨⟨(R Z270 u38 38),(R Z4866 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1372,(R Z6363 u28 28),Z1372,Z1372⟩,⟨Z2507,Z7213,Z2507,Z2507⟩,Z3620⟩,⟨⟨Z599,(R Z5313 u90 90),Z599,Z599⟩,⟨Z1600,Z6780,Z1600,Z1600⟩,⟨(R u20 Z2686 20),Z7484,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3873⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1826,Z6888,Z1826,Z1826⟩,⟨(R u57 Z3019 57),(R Z7688 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5701 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2251,Z7095,Z2251,Z2251⟩,Z3433⟩,⟨⟨(R u7 Z340 7),(R (R Z5196 u90 90) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6690,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2576,Z7288,Z2576,Z2576⟩,Z3666⟩,⟨⟨(R u14 Z667 14),(R (R Z5353 u90 90) u100 100),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1644,Z6802,Z1644,Z1644⟩,⟨Z2842,Z7516,Z2842,Z2842⟩,(R Z3992 u76 76)⟩,⟨⟨Z943,Z5515,Z943,Z943⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6919,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3071,(R Z7739 u28 28),Z3071,Z3071⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4794 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1199 20),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2316,Z7127,Z2316,Z2316⟩,Z3519⟩,⟨⟨Z440,Z5227,Z440,Z440⟩,⟨(R Z1495 u125 125),Z6737,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2619,Z7325,Z2619,Z2619⟩,Z3739⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6831,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7550,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u20 Z986 20),Z5565,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1995 7),(R Z6949 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),Z7799,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4419⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4828 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u121 Z1279 121),Z5855,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),Z7180,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5272,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1580,Z6755,Z1580,Z1580⟩,⟨Z2660,Z7420,Z2660,Z2660⟩,Z3830⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R Z5424 u48 48) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R Z1762 u100 100),Z6856,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2953 121),(R Z7594 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4256 u90 90)⟩,⟨⟨Z1070,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1070,Z1070⟩,⟨Z2159,(R Z6999 u28 28),Z2159,Z2159⟩,(R (R Z3258 u125 125) u128 128),Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4651 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),(R (R Z5679 u100 100) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2198,(R Z7072 u28 28),Z2198,Z2198⟩,Z3382⟩,⟨⟨(R u7 Z305 7),(R (R Z4870 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1378,(R Z6410 u28 28),Z1378,Z1378⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7220,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩,⟨⟨Z644,(R (R (R Z5320 u48 48) u90 90) u112 112),Z644,Z644⟩,⟨Z1604,Z6786,Z1604,Z1604⟩,⟨(R u120 Z2703 120),Z7494,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3877⟩,⟨⟨Z897,(R (R Z5481 u48 48) u112 112),Z897,Z897⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,⟨(R u57 Z3029 57),(R Z7694 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4769 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R Z5759 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z7100,Z2258,Z2258⟩,Z3447⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,⟨Z2584,Z7296,Z2584,Z2584⟩,Z3708⟩,⟨⟨Z705,(R (R Z5357 u90 90) u100 100),Z705,Z705⟩,⟨(R Z1655 u128 128),Z6807,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2850 u56 56),(R Z7523 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5525 u48 48) u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6926,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7745 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4383⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5806 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2321,Z7145,Z2321,Z2321⟩,Z3530⟩,⟨⟨Z456,(R (R Z5240 u48 48) u112 112),Z456,Z456⟩,⟨(R Z1499 u125 125),Z6742,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2634,(R Z7355 u28 28),Z2634,Z2634⟩,Z3763⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1714,Z6837,Z1714,Z1714⟩,⟨(R u57 Z2940 57),Z7565,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4199⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5571 u48 48) u112 112),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2086 57),Z6955,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z7828,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4448⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4832 u76 76),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5962,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7188,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3593⟩,⟨⟨Z547,(R Z5279 u107 107),Z547,Z547⟩,⟨Z1584,Z6760,Z1584,Z1584⟩,⟨Z2664,(R Z7445 u28 28),Z2664,Z2664⟩,Z3840⟩,⟨⟨(R u65 Z840 65),(R Z5434 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6866,Z1773,Z1773⟩,⟨(R u121 Z2961 121),Z7605,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z1082,(R (R Z5625 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2163,Z7041,Z2163,Z2163⟩,Z3319,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4656 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),(R Z5686 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z7080,Z2210,Z2210⟩,Z3388⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,Z6518,Z1388,Z1388⟩,⟨(R u121 Z2548 121),Z7244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨(R Z650 u78 78),(R Z5330 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6793,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2764 117),Z7501,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3881⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5493 u48 48) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1842,Z6897,Z1842,Z1842⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),(R (R Z5768 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7106,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3456⟩,⟨⟨(R u65 Z421 65),Z5208,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),Z6722,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2590,Z7305,Z2590,Z2590⟩,Z3715⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6811,Z1659,Z1659⟩,⟨(R u120 Z2856 120),(R Z7528 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨(R u20 Z971 20),Z5543,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6933,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3117,(R Z7750 u28 28),Z3117,Z3117⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4812 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5821 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z7167,Z2334,Z2334⟩,Z3563⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5251 u48 48) u100 100) u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6747,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2642,Z7403,Z2642,Z2642⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R Z5403 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u38 38),(R Z6842 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2944 57),Z7581,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4219 u107 107)⟩,⟨⟨(R Z1049 u53 53),(R (R Z5589 u100 100) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2117 121),(R Z6961 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,Z7849,Z3211,Z3211⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4842 u48 48) u76 76) u100 100) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,⟨(R Z2423 u48 48),Z7195,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3610⟩,⟨⟨Z553,(R (R Z5285 u48 48) u112 112),Z553,Z553⟩,⟨Z1589,Z6765,Z1589,Z1589⟩,⟨Z2669,(R Z7451 u28 28),Z2669,Z2669⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R Z5446 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z6879,Z1791,Z1791⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7616,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5633 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z7045,Z2171,Z2171⟩,Z3328,(R (R (R Z4595 u48 48) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4604 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R Z5664 u100 100),Z1107,Z1107⟩,⟨Z2183,(R Z7058 u28 28),Z2183,Z2183⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),Z6202,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7205 u28 28),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3615⟩,⟨⟨Z564,(R (R Z5297 u48 48) u112 112),Z564,Z564⟩,⟨Z1595,Z6775,Z1595,Z1595⟩,⟨Z2680,Z7472,Z2680,Z2680⟩,Z3864⟩,⟨⟨Z859,(R (R Z5466 u48 48) u112 112),Z859,Z859⟩,⟨Z1820,Z6885,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7633 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4287 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R Z5696 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z7092,Z2245,Z2245⟩,Z3427⟩,⟨⟨(R u7 Z336 7),(R Z4893 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,Z6622,Z1393,Z1393⟩,⟨Z2567,(R Z7255 u28 28),Z2567,Z2567⟩,Z3661⟩,⟨⟨(R u14 Z657 14),(R (R Z5340 u90 90) u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1638,Z6798,Z1638,Z1638⟩,⟨(R (R u117 Z2771 117) u125 125),Z7513,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u20 Z919 20),(R Z5512 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6909,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3055 121),(R Z7733 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4344 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1187 20),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7122,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3509⟩,⟨⟨(R u65 Z430 65),Z5221,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,Z6732,Z1481,Z1481⟩,⟨(R Z2611 u118 118),Z7314,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7542,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u20 Z980 20),(R Z5553 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1990 7),Z6946,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4400⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4821 u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u121 Z1274 121),(R (R Z5845 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2346 u125 125),Z7175,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨Z518,Z5269,Z518,Z518⟩,⟨Z1566,Z6752,Z1566,Z1566⟩,⟨Z2649,(R Z7413 u28 28),Z2649,Z2649⟩,Z3823⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),Z5421,(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1756 102),Z6850,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2949 121),(R Z7590 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4232⟩,⟨⟨(R u117 Z1058 117),Z5615,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2136,(R Z6982 u28 28),Z2136,Z2136⟩,Z3254,(R Z4511 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4627,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,(R Z5671 u100 100),Z1119,Z1119⟩,⟨Z2188,Z7068,Z2188,Z2188⟩,Z3359⟩,⟨⟨(R u102 Z292 102),(R Z4867 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1373,Z6366,Z1373,Z1373⟩,⟨(R u57 Z2509 57),Z7216,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R u14 Z609 14),(R (R Z5315 u90 90) u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1601,(R Z6783 u28 28),Z1601,Z1601⟩,⟨(R u120 Z2693 120),Z7486,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3874⟩,⟨⟨(R u20 Z877 20),(R Z5475 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,Z6889,Z1827,Z1827⟩,⟨(R u57 Z3020 57),(R Z7689 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z5707 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,Z7096,Z2252,Z2252⟩,Z3437⟩,⟨⟨(R u7 Z342 7),(R Z5198 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6694,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2579,Z7290,Z2579,Z2579⟩,Z3668⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1646,Z6803,Z1646,Z1646⟩,⟨Z2843,Z7518,Z2843,Z2843⟩,(R Z3996 u76 76)⟩,⟨⟨Z956,Z5516,Z956,Z956⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6920,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z3092 u64 64),(R Z7741 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4797 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5800 u48 48) u107 107) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2318,(R Z7128 u28 28),Z2318,Z2318⟩,Z3524⟩,⟨⟨(R u14 Z446 14),(R (R Z5228 u48 48) u112 112),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1496 u125 125),(R Z6738 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2620,Z7328,Z2620,Z2620⟩,Z3752⟩,⟨⟨(R u71 Z739 71),(R Z5391 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6832,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7561,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u20 Z989 20),(R (R Z5566 u48 48) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1996 7),Z6950,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3182 62),Z7801,(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4420⟩⟩,⟨⟨⟨Z163,(R (R Z4829 u76 76) u107 107),Z163,Z163⟩,⟨(R u121 Z1280 121),Z5856,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7184,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3579⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5275,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1581,Z6756,Z1581,Z1581⟩,⟨Z2661,Z7427,Z2661,Z2661⟩,Z3833⟩,⟨⟨(R u1 Z814 1),Z5425,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6859,Z1765,Z1765⟩,⟨(R u121 Z2955 121),(R Z7595 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1076,(R Z5619 u107 107),Z1076,Z1076⟩,⟨Z2160,Z7037,Z2160,Z2160⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4563 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4652 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5680 u48 48) u100 100) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2200,Z7075,Z2200,Z2200⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R (R Z4871 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,Z6434,Z1381,Z1381⟩,⟨(R u121 Z2541 121),Z7223,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R Z646 u78 78),(R Z5322 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1605,Z6789,Z1605,Z1605⟩,⟨(R (R Z2716 u84 84) u100 100),Z7495,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3878⟩,⟨⟨Z909,(R (R Z5488 u48 48) u112 112),Z909,Z909⟩,⟨Z1834,Z6893,Z1834,Z1834⟩,⟨(R u57 Z3030 57),(R Z7695 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4774 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R (R Z5761 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2262,Z7101,Z2262,Z2262⟩,Z3451⟩,⟨⟨(R u1 Z398 1),(R Z5203 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z6716,Z1461,Z1461⟩,⟨Z2585,(R Z7297 u28 28),Z2585,Z2585⟩,Z3710⟩,⟨⟨(R u7 Z707 7),(R (R Z5358 u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),(R Z6808 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7524 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R Z4012 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5526 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1955 102),Z6928,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3105,(R Z7746 u28 28),Z3105,Z3105⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5816 u107 107),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2325,Z7154,Z2325,Z2325⟩,Z3533⟩,⟨⟨(R u14 Z459 14),Z5241,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u126 Z1530 126),Z6744,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2635,Z7367,Z2635,Z2635⟩,Z3775⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z6839 u28 28),Z1726,Z1726⟩,⟨(R u57 Z2941 57),Z7566,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4207 u100 100)⟩,⟨⟨Z1023,Z5572,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z7830,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4452⟩⟩,⟨⟨⟨Z194,(R Z4836 u76 76),Z194,Z194⟩,⟨(R (R Z1311 u28 28) u30 30),Z5986,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7191,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3595⟩,⟨⟨Z548,(R Z5280 u107 107),Z548,Z548⟩,⟨Z1585,Z6761,Z1585,Z1585⟩,⟨Z2665,(R Z7446 u28 28),Z2665,Z2665⟩,Z3841⟩,⟨⟨(R u65 Z843 65),(R (R Z5436 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6867,Z1787,Z1787⟩,⟨(R u121 Z2962 121),Z7608,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4275 u90 90)⟩,⟨⟨Z1086,Z5626,Z1086,Z1086⟩,⟨Z2164,Z7042,Z2164,Z2164⟩,Z3321,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4667 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5687 u48 48) u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z7085 u28 28),Z2212,Z2212⟩,Z3390⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,Z6526,Z1389,Z1389⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7245,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨Z651,(R (R Z5331 u90 90) u107 107),Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6794,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7502 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3882⟩,⟨⟨(R Z915 u90 90),Z5494,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1843 u40 40),Z6898,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z3034 57),Z7714,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4778 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R (R Z5769 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z7112,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3500⟩,⟨⟨(R u65 Z422 65),(R Z5210 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z6724,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2596,Z7307,Z2596,Z2596⟩,Z3716⟩,⟨⟨(R u7 Z716 7),(R Z5376 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6812,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2858 120),(R Z7529 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R u20 Z973 20),(R (R Z5544 u48 48) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6935,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3118 u128 128),(R Z7751 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4393 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4813 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5822 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z7168,Z2336,Z2336⟩,Z3564⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5253 u100 100),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1553,Z6748,Z1553,Z1553⟩,⟨Z2643,Z7404,Z2643,Z2643⟩,Z3783⟩,⟨⟨Z758,(R Z5406 u90 90),Z758,Z758⟩,⟨(R u102 Z1743 102),(R Z6844 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2945 57),Z7584,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4220 u107 107)⟩,⟨⟨Z1051,(R Z5590 u100 100),Z1051,Z1051⟩,⟨(R u121 Z2119 121),Z6964,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z7852,Z3231,Z3231⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4843 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z6074,Z1358,Z1358⟩,⟨Z2427,Z7198,Z2427,Z2427⟩,Z3611⟩,⟨⟨Z555,Z5287,Z555,Z555⟩,⟨Z1590,Z6766,Z1590,Z1590⟩,⟨(R u20 Z2670 20),Z7454,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6880,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7627,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4283 u90 90)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5636 u48 48) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2173,Z7049,Z2173,Z2173⟩,Z3333,(R (R (R Z4596 u48 48) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4619 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1110,(R (R (R Z5665 u48 48) u100 100) u112 112),Z1110,Z1110⟩,⟨Z2185,Z7061,Z2185,Z2185⟩,Z3352⟩,⟨⟨Z247,(R Z4862 u76 76),Z247,Z247⟩,⟨(R Z1366 u28 28),Z6322,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z7207,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3616⟩,⟨⟨(R Z570 u28 28),Z5301,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1597,Z6776,Z1597,Z1597⟩,⟨(R u20 Z2681 20),Z7477,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3866⟩,⟨⟨Z864,Z5467,Z864,Z864⟩,⟨Z1821,Z6886,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7639,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),(R Z5697 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,Z7093,Z2246,Z2246⟩,Z3428⟩,⟨⟨(R u7 Z337 7),(R Z5193 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,Z6638,Z1427,Z1427⟩,⟨Z2572,Z7262,Z2572,Z2572⟩,Z3663⟩,⟨⟨(R u14 Z663 14),(R Z5344 u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1640,Z6799,Z1640,Z1640⟩,⟨(R u62 Z2790 62),Z7514,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u20 Z922 20),Z5513,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1897 u53 53),Z6915,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3057 121),(R Z7734 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1193 20),(R Z5794 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2295,Z7124,Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u65 Z431 65),(R Z5223 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z6733,Z1487,Z1487⟩,⟨(R Z2612 u118 118),Z7318,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R (R Z5384 u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z6819 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2911 120),Z7548,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z5558 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1992 7),Z6947,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7764 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4404⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4825 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 Z1276 121),(R (R Z5846 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),(R Z7178 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨Z519,(R (R Z5270 u48 48) u112 112),Z519,Z519⟩,⟨Z1574,Z6753,Z1574,Z1574⟩,⟨Z2655,Z7416,Z2655,Z2655⟩,Z3824⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R Z5422 u107 107),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R u102 Z1757 102),Z6853,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4236⟩,⟨⟨(R u117 Z1064 117),Z5616,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,Z6985,Z2151,Z2151⟩,Z3255,(R Z4512 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4649 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u118 118),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2194,Z7069,Z2194,Z2194⟩,Z3372⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4868 u76 76) u107 107),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1375,Z6390,Z1375,Z1375⟩,⟨(R u57 Z2522 57),(R Z7217 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩,⟨⟨Z625,(R Z5317 u90 90),Z625,Z625⟩,⟨Z1602,Z6784,Z1602,Z1602⟩,⟨Z2694,Z7490,Z2694,Z2694⟩,Z3875⟩,⟨⟨(R u20 Z879 20),(R Z5476 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1828,Z6890,Z1828,Z1828⟩,⟨(R u57 Z3021 57),(R Z7690 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R Z7097 u28 28),Z2256,Z2256⟩,Z3443⟩,⟨⟨Z387,(R (R Z5199 u90 90) u107 107),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z6713,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2581,Z7293,Z2581,Z2581⟩,Z3670⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5355 u90 90) u100 100),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1649,Z6804,Z1649,Z1649⟩,⟨(R (R Z2848 u53 53) u56 56),Z7520,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4000 u76 76)⟩,⟨⟨Z958,(R Z5522 u100 100),Z958,Z958⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6922 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7742 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4798 u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2319,(R Z7133 u28 28),Z2319,Z2319⟩,Z3525⟩,⟨⟨(R u14 Z452 14),Z5229,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1497 u125 125),Z6739,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2623,(R Z7333 u28 28),Z2623,Z2623⟩,Z3754⟩,⟨⟨(R u71 Z740 71),(R Z5392 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6833,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2938 57),Z7562,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4195⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5567 u48 48) u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1997 7),Z6952,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),Z7813,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4442 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4830 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1282 u90 90),Z5868,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7185,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3589⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5277 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1582,Z6757,Z1582,Z1582⟩,⟨Z2662,Z7437,Z2662,Z2662⟩,Z3835⟩,⟨⟨(R u1 Z817 1),Z5426,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,Z6861,Z1767,Z1767⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4260 u90 90)⟩,⟨⟨Z1077,(R Z5623 u107 107),Z1077,Z1077⟩,⟨Z2161,Z7038,Z2161,Z2161⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4564 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4654 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u118 118),(R Z5681 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z7078,Z2207,Z2207⟩,Z3385⟩,⟨⟨(R u71 Z324 71),(R (R Z4875 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z6502,Z1384,Z1384⟩,⟨(R u121 Z2542 121),Z7224,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R Z647 u78 78),(R Z5326 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1606,Z6790,Z1606,Z1606⟩,⟨(R u117 Z2757 117),Z7497,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3879⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5489 u48 48) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,Z6894,Z1838,Z1838⟩,⟨(R u57 Z3031 57),(R Z7696 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4315⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4775 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z5766,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u48 48),Z7103,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3452⟩,⟨⟨(R u65 Z415 65),(R Z5206 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),Z6718,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2586,Z7300,Z2586,Z2586⟩,Z3712⟩,⟨⟨(R u7 Z710 7),(R (R Z5362 u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),Z6809,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7525 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z968 u84 84),(R Z5531 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1957 102),Z6931,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3106,(R Z7747 u28 28),Z3106,Z3106⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4804 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R (R Z5817 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2330,Z7156,Z2330,Z2330⟩,Z3534⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5249 u100 100) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z6745,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2637,Z7392,Z2637,Z2637⟩,Z3776⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1727,(R Z6840 u28 28),Z1727,Z1727⟩,⟨(R u57 Z2942 57),(R Z7568 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4215⟩,⟨⟨Z1044,Z5576,Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z6957,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z7831,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4837 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1312 u28 28),(R Z5990 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,(R Z7192 u28 28),Z2401,Z2401⟩,Z3596⟩,⟨⟨Z550,(R Z5283 u107 107),Z550,Z550⟩,⟨Z1586,Z6762,Z1586,Z1586⟩,⟨Z2666,(R Z7449 u28 28),Z2666,Z2666⟩,Z3854⟩,⟨⟨(R u65 Z845 65),Z5437,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6868,Z1788,Z1788⟩,⟨(R u121 Z2963 121),Z7614,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4276 u90 90)⟩,⟨⟨Z1088,Z5627,Z1088,Z1088⟩,⟨Z2166,(R Z7043 u28 28),Z2166,Z2166⟩,Z3326,(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4668 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z7086,Z2213,Z2213⟩,Z3422⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z6554 u28 28),Z1390,Z1390⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7249 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3653⟩,⟨⟨(R u14 Z653 14),(R Z5332 u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6795,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7506,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5498,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1844 u40 40),Z6899,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z3045 121),Z7715,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4779 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R (R Z5772 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7118 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3503⟩,⟨⟨(R u65 Z424 65),Z5212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,Z6727,Z1475,Z1475⟩,⟨Z2602,Z7309,Z2602,Z2602⟩,Z3718⟩,⟨⟨(R u7 Z719 7),(R Z5377 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6814,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2860 120),(R Z7530 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨(R u20 Z974 20),Z5545,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6936 u28 28),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3119 u128 128),(R Z7752 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R Z4395 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4814 u76 76) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5838 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u125 125),Z7170,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩,⟨⟨Z503,(R Z5256 u100 100),Z503,Z503⟩,⟨Z1554,Z6749,Z1554,Z1554⟩,⟨Z2645,Z7407,Z2645,Z2645⟩,Z3784⟩,⟨⟨(R u14 Z761 14),(R Z5407 u90 90),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u102 Z1744 102),(R Z6845 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2946 57),Z7586,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4223⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),Z6967,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3232 u64 64),(R (R (R Z4486 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4844 u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1362 u28 28),Z6086,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2443,Z7200,Z2443,Z2443⟩,Z3612⟩,⟨⟨Z557,(R (R Z5292 u48 48) u112 112),Z557,Z557⟩,⟨Z1591,(R Z6769 u28 28),Z1591,Z1591⟩,⟨Z2674,Z7461,Z2674,Z2674⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R Z5448 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6881,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7628,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4284 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5637 u48 48) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2175,Z7051,Z2175,Z2175⟩,Z3337,(R Z4598 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25463 ok25463)
