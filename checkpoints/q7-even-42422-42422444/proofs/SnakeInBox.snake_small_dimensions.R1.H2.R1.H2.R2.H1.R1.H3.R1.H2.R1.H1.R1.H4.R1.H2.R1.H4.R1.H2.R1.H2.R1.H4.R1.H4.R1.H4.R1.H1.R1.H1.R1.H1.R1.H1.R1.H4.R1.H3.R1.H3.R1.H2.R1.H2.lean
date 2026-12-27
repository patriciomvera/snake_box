import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s28231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645112806801432) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 7822338321638029361206) (lf 4362346513) (lf 4362346513)) (node (lf 129206375243971) (lf 8781541968785162420236) (lf 129206375243971) (lf 129206375243971)) (lf 3178761)) (node (node (lf 94568470151309) (lf 102265050841116) (lf 94568470151309) (lf 94568470151309)) (node (lf 12550791331) (lf 918844283200045128) (lf 12550791331) (lf 12550791331)) (node (lf 14698569923) (lf 936849888300892192) (lf 14698569923) (lf 14698569923)) (lf 3277119)) (node (node (lf 29139004497941) (lf 954875276826345512) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 128658162139236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 972891881472655422) (lf 7181475939) (lf 7181475939)) (lf 3391859)) (node (node (lf 85231410240267290920763402) (lf 954857687056285740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 7674584199774221926408) (lf 14161600707) (lf 14161600707)) (lf 1648378493358686254) (lf 125353386082356))) (node (node (node (lf 1597587) (lf 10201071640) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 128655075131446) (lf 1368227) (lf 1368227)) (node (lf 12249124504285802504266) (lf 972886381095862292) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 3326223)) (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 11879686285) (lf 128656283091016) (lf 11879686285) (lf 11879686285)) (node (lf 12618104422856248672278) (lf 909828290805055524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195211)) (node (node (lf 47830836387863) (lf 704552) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322647) (lf 101165137092630) (lf 135802505322647) (lf 135802505322647)) (lf 1892455) (lf 3506557)) (node (node (lf 981886983952621714) (lf 12214255668) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125358554284226) (lf 7674701293364533772296) (lf 125358554284226) (lf 125358554284226)) (lf 974931) (lf 981886979388424203))) (node (node (node (lf 1368199) (lf 128653061865496) (lf 1368199) (lf 1368199)) (node (lf 125355869642914) (lf 8486457139288823463994) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 909828289865531414) (lf 7449731143) (lf 7449731143)) (lf 3391773)) (node (node (lf 5435957257) (lf 10469965852) (lf 5435957257) (lf 5435957257)) (node (lf 1564847) (lf 126457528238156) (lf 1564847) (lf 1564847)) (node (lf 120410684874907) (lf 8191246172719034187814) (lf 120410684874907) (lf 120410684874907)) (lf 3490133)) (node (node (lf 1253401) (lf 94563771777068) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 5534689829625983565832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1108012517094375590) (lf 1026906483658555403)) (node (node (lf 87971467575436) (lf 13690830900) (lf 87971467575436) (lf 87971467575436)) (node (lf 927851487757353094) (lf 828743704692031500) (lf 927851487757353094) (lf 927851487757353094)) (lf 958565) (lf 1026930675263766600))) (node (node (node (lf 109961364447366) (lf 7822194192156302082076) (lf 109961364447366) (lf 109961364447366)) (node (lf 8486322024707295297670) (lf 981901273039798336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448785) (lf 909828290133966874) (lf 5436448785) (lf 5436448785)) (lf 3178801)) (node (node (lf 1543675923) (lf 1026920777309929512) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 125352379449430) (lf 1466419) (lf 1466419)) (node (lf 6376087639) (lf 909831590682116158) (lf 6376087639) (lf 6376087639)) (lf 3457381)) (node (node (lf 101715094446217) (lf 102266124582956) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015844192430) (lf 5903651732698609958920) (lf 105015844192430) (lf 105015844192430)) (lf 13355992209000642732106) (lf 819749693805658123)) (node (node (lf 12819112095) (lf 1053967664244621364) (lf 12819112095) (lf 12819112095)) (node (lf 14564335817) (lf 828750301761896460) (lf 14564335817) (lf 14564335817)) (lf 1007709) (lf 119855828107354)))) (node (node (node (node (lf 548869) (lf 10200875032) (lf 548869) (lf 548869)) (node (lf 725166411895472272) (lf 8412670160794827784246) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314768067) (lf 972859992816402452) (lf 129207314768067) (lf 129207314768067)) (lf 3293449)) (node (node (lf 253969) (lf 1035913683047809052) (lf 253969) (lf 253969)) (node (lf 128654538801314) (lf 116561655005256) (lf 128654538801314) (lf 128654538801314)) (node (lf 1531287651155091538) (lf 7453376406470775062560) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3408193)) (node (node (lf 83417800140907063963435012) (lf 1053954470104891432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 15704457322) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789635) (lf 8191291226307494019142) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 102815008792731) (lf 8634058105779951190060) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758963907) (lf 7674593206973476683784) (lf 13758963907) (lf 13758963907)) (lf 16040943791) (lf 1105972))) (node (node (node (lf 1409359877) (lf 8412634115505134338072) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 102260353269818) (lf 1859747) (lf 1859747)) (node (lf 13758980237) (lf 5903651740395191353366) (lf 13758980237) (lf 13758980237)) (lf 3162391)) (node (node (lf 1695879) (lf 116558702215196) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 8634031101774372962380) (lf 1433647) (lf 1433647)) (node (lf 14564360344) (lf 828759099599880230) (lf 14564360344) (lf 14564360344)) (lf 3457357)) (node (node (lf 84023517438318590189256710) (lf 1053967664244621352) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 14497022075) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6912794663) (lf 102263641554955)) (node (node (lf 15944730714125) (lf 125351036977204) (lf 15944730714125) (lf 15944730714125)) (node (lf 47833655337027) (lf 8191246156226359771144) (lf 47833655337027) (lf 47833655337027)) (lf 811091) (lf 12482723851))) (node (node (node (lf 22541666230281) (lf 819740897712603164) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 119859250413626) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966989007) (lf 7674737329858134196246) (lf 14966989007) (lf 14966989007)) (lf 3178785)) (node (node (lf 9731940489) (lf 1026915279751708712) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1035944469373567060) (lf 16040583343) (lf 16040583343)) (node (lf 120410617757850) (lf 999917875672891430) (lf 120410617757850) (lf 120410617757850)) (lf 3490135)) (node (node (lf 18143619751945) (lf 94566053478444) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454618) (lf 6493920521460625080328) (lf 104466155454618) (lf 104466155454618)) (lf 6913040457) (lf 3489988619)) (node (node (lf 2214846491) (lf 1053958868151468084) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 7674512144379207122956) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495) (lf 13422878792))) (node (node (node (lf 614411) (lf 954848888547082268) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 14227767360) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432137) (lf 999917874867585050) (lf 14027432137) (lf 14027432137)) (lf 3375413)) (node (node (lf 1812127763) (lf 102262634922024) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 15704342614) (lf 3691405347) (lf 3691405347)) (node (lf 14967062686) (lf 1071961177267748926) (lf 14967062686) (lf 14967062686)) (lf 3359083)) (node (node (lf 119307817394313) (lf 981879282807078956) (lf 119307817394313) (lf 119307817394313)) (node (lf 860289795624386718) (lf 6493974564656153624584) (lf 860289795624386718) (lf 860289795624386718)) (lf 130857656139978) (lf 981879282806915083)) (node (node (lf 14966579355) (lf 128650914381876) (lf 14966579355) (lf 14966579355)) (node (lf 972891882211819656) (lf 6494001588452941152268) (lf 972891882211819656) (lf 972891882211819656)) (lf 3187075) (lf 15301640203)))) (node (node (node (node (lf 286739) (lf 1035911484024455192) (lf 286739) (lf 286739)) (node (lf 88521290481808) (lf 1026920777310191670) (lf 88521290481808) (lf 88521290481808)) (node (lf 1053962173263995074) (lf 972865490374623252) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3244301)) (node (node (lf 385035) (lf 8486403079600620503068) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 972888580924456992) (lf 14295916693) (lf 14295916693)) (lf 3547567)) (node (node (lf 117108525670547) (lf 1026937269984591912) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 693631316683603980) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007331) (lf 999917878088810570) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 120409073885339) (lf 1026915281094344748) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369609411) (lf 7674638242969750470664) (lf 15369609411) (lf 15369609411)) (lf 1076488969238724782) (lf 100064618348598))) (node (node (node (lf 2483200005) (lf 8486457120597125791768) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 900822188109135930) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 828750302432985110) (lf 5436465227) (lf 5436465227)) (lf 3293463)) (node (node (lf 927837191354318982) (lf 119857237147676) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 112158239801420) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 936849888703545382) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 100615582834835) (lf 126451891093544) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416630936) (lf 5903588682303826657288) (lf 12416630936) (lf 12416630936)) (lf 131407143526567) (lf 900803497418096664)) (node (node (lf 10478164980977407000588) (lf 109959216431156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 8191291192222633558024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023651) (lf 125353386082368))) (node (node (node (lf 79791760533807327459983364) (lf 954848888546983964) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553286) (lf 128655343566906) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714443) (lf 999917874599149590) (lf 16040714443) (lf 16040714443)) (lf 3227943)) (node (node (lf 10805715081) (lf 100059182432296) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 125358553464916) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241869901) (lf 936849889374634032) (lf 6241869901) (lf 6241869901)) (lf 3490139)) (node (node (lf 101715631349911) (lf 7527091331768779194412) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244511) (lf 7674512142180183867400) (lf 35738356244511) (lf 35738356244511)) (lf 6912811049) (lf 116553870016523)) (node (node (lf 2080595991) (lf 125351037157428) (lf 2080595991) (lf 2080595991)) (node (lf 4899528713) (lf 828744804203675660) (lf 4899528713) (lf 4899528713)) (lf 7986667575) (lf 1026937269984591883))) (node (node (node (lf 80999653353768227677749252) (lf 85769960456220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 119854821228608) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 828753601639006240) (lf 1728595) (lf 1728595)) (lf 3506485)) (node (node (lf 14161191059) (lf 524328) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 6376005665) (lf 1071965575314260038) (lf 6376005665) (lf 6376005665)) (lf 3211631)) (node (node (lf 7969714099905612644488) (lf 7822338316140471222316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926222913568) (lf 7453205256490795139080) (lf 175926222913568) (lf 175926222913568)) (lf 7315693645) (lf 9060220980)) (node (node (lf 8191210140627843104918) (lf 8412553067204515938358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829979639883) (lf 855785093665898508) (lf 58829979639883) (lf 58829979639883)) (lf 3260675) (lf 15704580202)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 936849887495585812) (lf 44535388921869) (lf 44535388921869)) (lf 3211535)) (node (node (lf 647215) (lf 8043699236229295472668) (lf 647215) (lf 647215)) (node (lf 1351139265060642852) (lf 8634112164368642523208) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 47834326425623) (lf 828753601907441700) (lf 47834326425623) (lf 47834326425623)) (lf 3260743)) (node (node (lf 116558702747794) (lf 14227767336) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 855760903269236748) (lf 105015642841239) (lf 105015642841239)) (lf 7315693605) (lf 3391869)) (node (node (lf 120409073868947) (lf 128654404042796) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674953) (lf 909828288926007304) (lf 15369674953) (lf 15369674953)) (lf 1712305) (lf 1026920777309929483))) (node (node (node (lf 319495) (lf 10201251864) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8486421110491804434490) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 8191075027137100775446) (lf 5302214727) (lf 5302214727)) (lf 3195163)) (node (node (lf 3288473613) (lf 8634112140179386712092) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8486529206778466173004) (lf 11879702695) (lf 11879702695)) (node (lf 104576584816600607743361050) (lf 8191210143922015158310) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375445)) (node (node (lf 711652314142883974) (lf 983080) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515672) (lf 7453115184498247565320) (lf 1515672) (lf 1515672)) (lf 131407143297191) (lf 819740903148535836)) (node (node (lf 86322065875085) (lf 981896874993221684) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986883) (lf 5903624713299868942348) (lf 113812943986883) (lf 113812943986883)) (lf 1859763) (lf 918844284206678088))) (node (node (node (lf 110511187435657) (lf 85769960357916) (lf 110511187435657) (lf 110511187435657)) (node (lf 819750800901554310) (lf 954875276826345536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092566125297862) (lf 8191075029336124031002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3391789)) (node (node (lf 14027071633) (lf 837769590141796392) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681310224) (lf 14228062292) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820749) (lf 7674737344151785357360) (lf 6241820749) (lf 6241820749)) (lf 3440993)) (node (node (lf 119309428007063) (lf 8633895976193365557292) (lf 119309428007063) (lf 119309428007063)) (node (lf 11732412989545260630046) (lf 6124994647185017716744) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8120770601) (lf 9060679720)) (node (node (lf 6375596055) (lf 1053962166686400564) (lf 6375596055) (lf 6375596055)) (node (lf 13490512009) (lf 7305604284502109274124) (lf 13490512009) (lf 13490512009)) (lf 1007723) (lf 14227767307))) (node (node (node (lf 95118293082253) (lf 8412535038512355262492) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016813) (lf 128650914381888) (lf 15772016813) (lf 15772016813)) (node (lf 5839151123) (lf 828759099197227040) (lf 5839151123) (lf 5839151123)) (lf 3391803)) (node (node (lf 12013756563) (lf 1035937872303685672) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 8634112179761805312100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520355377184) (lf 999913478834339920) (lf 193520355377184) (lf 193520355377184)) (lf 3309935)) (node (node (lf 7969822190145161560200) (lf 918828890037256236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663171) (lf 8781370829800298774536) (lf 1663171) (lf 1663171)) (lf 61030076833839) (lf 116557292929076)) (node (node (lf 2214830097) (lf 1026920777310011446) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455107) (lf 999900281742016524) (lf 113813212455107) (lf 113813212455107)) (lf 3416479) (lf 702645107438092312))))) (node (node (node (node (node (lf 90117) (lf 85772107743256) (lf 90117) (lf 90117)) (node (lf 87045020344130017658339344) (lf 8043699250522946633782) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129207314784459) (lf 972888579582279692) (lf 129207314784459) (lf 129207314784459)) (lf 3211529)) (node (node (lf 112160656195725) (lf 900805692213428252) (lf 112160656195725) (lf 112160656195725)) (node (lf 15772115119) (lf 112163608428616) (lf 15772115119) (lf 15772115119)) (node (lf 14698569875) (lf 118759605141536) (lf 14698569875) (lf 14698569875)) (lf 3309887)) (node (node (lf 46731190542357) (lf 112155958018088) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 15301804132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 972888583474593862) (lf 7181492323) (lf 7181492323)) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 116559775957036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 6494001586253917896712) (lf 15235342531) (lf 15235342531)) (lf 13503516619794991923246) (lf 125351036878859))) (node (node (node (lf 1597603) (lf 8043681219631762702360) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 12214796342) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601153036) (lf 8191246162823429537812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3178773)) (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 11611185293) (lf 13422755912) (lf 11611185293) (lf 11611185293)) (node (lf 12618104419007622332438) (lf 118759605174308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3342667)) (node (node (lf 47832447000599) (lf 119854821228584) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 101166076616740) (lf 135801968320663) (lf 135801968320663)) (lf 6913024071) (lf 3539325)) (node (node (lf 1286173) (lf 12482723892) (lf 1286173) (lf 1286173)) (node (lf 125358554316994) (lf 8191210127429340741640) (lf 125358554316994) (lf 125358554316994)) (lf 974899) (lf 1026922976333217803))) (node (node (node (lf 1630343) (lf 10201530392) (lf 1630343) (lf 1630343)) (node (lf 15302230181) (lf 954865383637680186) (lf 15302230181) (lf 15302230181)) (node (lf 7449862223) (lf 118759605059606) (lf 7449862223) (lf 7449862223)) (lf 3440925)) (node (node (lf 3288604689) (lf 94561490010152) (lf 3288604689) (lf 3288604689)) (node (lf 1958063) (lf 1053954471044661324) (lf 1958063) (lf 1958063)) (node (lf 122060489244874) (lf 8781559997477323096102) (lf 122060489244874) (lf 122060489244874)) (lf 3539285)) (node (node (lf 18143619768341) (lf 981879282806980652) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414197357163462682) (lf 5682263782215928414216) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 1108016365720617126) (lf 1035913685262712860)) (node (node (lf 86321998758028) (lf 981901273039798324) (lf 86321998758028) (lf 86321998758028)) (node (lf 8486430125394151096454) (lf 7010429357724455305228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958549) (lf 1035937874518523976))) (node (node (node (lf 900803498022609030) (lf 8412490002516081475612) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663461) (lf 1026937269984591936) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396576851988690042896) (lf 118759605092378) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211569)) (node (node (lf 1812111379) (lf 1035927976698888232) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 15301640278) (lf 3691421747) (lf 3691421747)) (node (lf 6376054815) (lf 936853188446388286) (lf 6376054815) (lf 6376054815)) (lf 3178857)) (node (node (lf 119307280490633) (lf 918828887084367916) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015844192414) (lf 828747002958528520) (lf 105015844192414) (lf 105015844192414)) (lf 13355992207901063921738) (lf 837764092583575563)) (node (node (lf 14966595743) (lf 125352379449396) (lf 14966595743) (lf 14966595743)) (node (lf 14027399305) (lf 7305631306099873546252) (lf 14027399305) (lf 14027399305)) (lf 893021) (lf 14630838362)))) (node (node (node (node (lf 155659) (lf 774702702281457688) (lf 155659) (lf 155659)) (node (lf 725166411895472272) (lf 954863184614424630) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 981897982156300482) (lf 972862191839690772) (lf 981897982156300482) (lf 981897982156300482)) (lf 3326217)) (node (node (lf 385041) (lf 85769960554524) (lf 385041) (lf 385041)) (node (lf 128655344124076) (lf 981894675970048072) (lf 128655344124076) (lf 128655344124076)) (node (lf 12544308438262509879316) (lf 7674737335355692335136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3440961)) (node (node (lf 83418980732527781374738436) (lf 112158239719464) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 720650715424620552) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789603) (lf 8781587036667273412678) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 120407194837147) (lf 981879284820557868) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295834819) (lf 972868788104249352) (lf 14295834819) (lf 14295834819)) (lf 16040911055) (lf 425995))) (node (node (node (lf 2483101701) (lf 8486421091800106762264) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1026922976333267002) (lf 1351717) (lf 1351717)) (node (lf 14027432077) (lf 828747003898052630) (lf 14027432077) (lf 14027432077)) (lf 3211543)) (node (node (lf 1433759) (lf 981870486714236956) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 954875279242330188) (lf 3288719399) (lf 3288719399)) (node (lf 14564262040) (lf 855785095410728998) (lf 14564262040) (lf 14564262040)) (lf 3490125)) (node (node (lf 84023517546404981246148614) (lf 125352379449384) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 5460866824533992112136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029808365639) (lf 9060401163)) (node (node (lf 18143888187405) (lf 8053588020) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 7674755336560062316552) (lf 47834058006599) (lf 47834058006599)) (lf 811059) (lf 109960223064128))) (node (node (node (lf 40133852274697) (lf 85766202261532) (lf 40133852274697) (lf 40133852274697)) (node (lf 88858040197222780681601030) (lf 125356808634426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 972886381230080022) (lf 16040730831) (lf 16040730831)) (lf 3244321)) (node (node (lf 10805715085) (lf 1053936877918584872) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 14227783764) (lf 1450033) (lf 1450033)) (node (lf 999919527894007962) (lf 8781650069469870669862) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359067)) (node (node (lf 1261025489527685140) (lf 11543150636) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564735) (lf 828743704423596040) (lf 1564735) (lf 1564735)) (lf 6913040425) (lf 100059182333963)) (node (node (lf 2214846487) (lf 116556286296116) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 972858892767887372) (lf 1646665) (lf 1646665)) (lf 8121147479) (lf 112159246434380))) (node (node (node (lf 1155085) (lf 1026906483658752028) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 125351037157440) (lf 3288670247) (lf 3288670247)) (node (lf 14027432081) (lf 7305649331493499338784) (lf 14027432081) (lf 14027432081)) (lf 3391797)) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 983126) (lf 12550856883) (lf 12550856883)) (node (lf 122610177917086) (lf 936857586492899398) (lf 122610177917086) (lf 122610177917086)) (lf 3441003)) (node (node (lf 119309428072601) (lf 1026915279751872556) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356162593) (lf 828750301493461000) (lf 35738356162593) (lf 35738356162593)) (lf 7315742821) (lf 1026915279751708683)) (node (node (lf 12819095703) (lf 15704342580) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 828753600296828940) (lf 1663051) (lf 1663051)) (lf 3195139) (lf 126452897874022)))) (node (node (node (node (lf 548883) (lf 83570937200664) (lf 548883) (lf 548883)) (node (lf 88521156264080) (lf 100063611895862) (lf 88521156264080) (lf 88521156264080)) (node (lf 1053962173398212802) (lf 6494001592850987663380) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3260685)) (node (node (lf 385031) (lf 900805695434719260) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 8486529204579442917448) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368533) (lf 972891879459389472) (lf 14564368533) (lf 14564368533)) (lf 3162439)) (node (node (lf 117108525703317) (lf 1035944469373550632) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 720652914447876108) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772442819) (lf 999917878491463760) (lf 15772442819) (lf 15772442819)) (lf 3187075)) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369674947) (lf 972874285662470152) (lf 15369674947) (lf 15369674947)) (lf 1958097) (lf 900819990092513334))) (node (node (node (lf 1105927) (lf 8634031073187070640152) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 109963645616186) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 7010483406417541988374) (lf 5436465223) (lf 5436465223)) (lf 3326231)) (node (node (lf 1187857) (lf 8634103132980131954716) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 8634058123372137234508) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961290) (lf 118759605190694) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244369)) (node (node (lf 100615985504407) (lf 15435874344) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515702) (lf 6124949611188743929864) (lf 1515702) (lf 1515702)) (lf 127008828350631) (lf 83571944112152)) (node (node (lf 10478164982626875768844) (lf 13422362676) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217821732469624815622) (lf 999917873659625480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023635) (lf 128651921014848))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658653724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 12483231802) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 7010483408616565243930) (lf 14966972615) (lf 14966972615)) (lf 3260711)) (node (node (lf 11879456905) (lf 112155286732840) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 126458065109076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 761941) (lf 118759605272624) (lf 761941) (lf 761941)) (lf 3318163)) (node (node (lf 119307817394327) (lf 819749695953223724) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576148527) (lf 972858892499451912) (lf 34638576148527) (lf 34638576148527)) (lf 8121000009) (lf 119852807553035)) (node (node (lf 4228112411) (lf 128649974693940) (lf 4228112411) (lf 4228112411)) (node (lf 5436416009) (lf 7305586270103599759372) (lf 5436416009) (lf 5436416009)) (lf 16577781943) (lf 1053958870097805396))) (node (node (node (lf 81000833945388945089052676) (lf 10469408796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2751766537) (lf 14630469696) (lf 2751766537) (lf 2751766537)) (node (lf 5839167571) (lf 7305658338692754096160) (lf 5839167571) (lf 5839167571)) (lf 3522869)) (node (node (lf 10403111059) (lf 918844280247222312) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1053962167626055770) (lf 12550824083) (lf 12550824083)) (node (lf 193520355475536) (lf 118760813297738) (lf 193520355475536) (lf 193520355475536)) (lf 3244399)) (node (node (lf 7969822190145161576596) (lf 8043699245025388494892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 7674566185375712411656) (lf 1597507) (lf 1597507)) (lf 7315693613) (lf 109960223064116)) (node (node (lf 1318945) (lf 900819985864589366) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 891813890684928012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3293443) (lf 983047)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 8634103147273783115830) (lf 1351843) (lf 1351843)) (node (lf 51132458688525) (lf 118759605043220) (lf 51132458688525) (lf 51132458688525)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 8412634117704157593628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351139264859242508) (lf 1035937873511891016) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 52232641372183) (lf 7674593222366639472676) (lf 52232641372183) (lf 52232641372183)) (lf 3293511)) (node (node (lf 116558702772373) (lf 125351037157416) (lf 116558702772373) (lf 116558702772373)) (node (lf 100617327796375) (lf 891789700288266252) (lf 100617327796375) (lf 100617327796375)) (lf 13134604257418382426148) (lf 3416479)) (node (node (lf 837756402579759250) (lf 11543707692) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15369674957) (lf 936849886690279432) (lf 15369674957) (lf 15369674957)) (lf 15973613744) (lf 12214919222))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 11544076450) (lf 918836586618650682) (lf 11544076450) (lf 11544076450)) (node (lf 6375989323) (lf 828753600967917590) (lf 6375989323) (lf 6375989323)) (lf 3244315)) (node (node (lf 5435957261) (lf 126454307012636) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8634103159368411021388) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 7453376409769309945894) (lf 122610245066955) (lf 122610245066955)) (lf 3391829)) (node (node (lf 819738705199775878) (lf 819749693805723692) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 7674476113383164837896) (lf 1531963) (lf 1531963)) (lf 1108016365720846534) (lf 837755296490422283)) (node (node (lf 88521223348365) (lf 1026932871938015284) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520195) (lf 6051198665889813790732) (lf 127007083520195) (lf 127007083520195)) (lf 1728691) (lf 954873081225707592))) (node (node (node (lf 83572548509830) (lf 10469310492) (lf 83572548509830) (lf 83572548509830)) (node (lf 1035923583015338118) (lf 112155958018112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 828752501724708890) (lf 1712209) (lf 1712209)) (lf 3440941)) (node (node (lf 14027202705) (lf 900819985864507432) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 1035947767908483158) (lf 11879702701) (lf 11879702701)) (node (lf 6241820701) (lf 972886382974910512) (lf 6241820701) (lf 6241820701)) (lf 3490145)) (node (node (lf 88520954912905) (lf 819749698234925100) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 828744803935240200) (lf 105015911309487) (lf 105015911309487)) (lf 1621351947657871400) (lf 1105960)) (node (node (lf 6375858207) (lf 119854821228596) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013063) (lf 7453178237092054122508) (lf 119311039013063) (lf 119311039013063)) (lf 1007707) (lf 1106006))) (node (node (node (lf 112710479126669) (lf 819740902141902876) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550774947) (lf 15704342592) (lf 12550774947) (lf 12550774947)) (node (lf 14698586323) (lf 7305703374689027883040) (lf 14698586323) (lf 14698586323)) (lf 3440955)) (node (node (lf 14161240211) (lf 1053952271081603112) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 1035953266674679908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520221159456) (lf 122060287705182) (lf 193520221159456) (lf 193520221159456)) (lf 3342703)) (node (node (lf 1269787) (lf 112161729380396) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (lf 1648378493627318350) (lf 116553870114827)) (node (node (lf 4362346525) (lf 8043681236124437119030) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 7453376395475658784780) (lf 120410416455883) (lf 120410416455883)) (lf 3449251) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 155653) (lf 819738698689347608) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8486421108292781178934) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410416439491) (lf 999917873928060940) (lf 120410416439491) (lf 120410416439491)) (lf 3227913)) (node (node (lf 112161729937549) (lf 981870486714056732) (lf 112161729937549) (lf 112161729937549)) (node (lf 15772115107) (lf 8486457146985404858440) (lf 15772115107) (lf 15772115107)) (node (lf 981901281160872082) (lf 999900283084193824) (lf 981901281160872082) (lf 981901281160872082)) (lf 3350935)) (node (node (lf 46732801155093) (lf 1026932871938015272) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 128658296356966) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504023779) (lf 8781560015069509140550) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 94566053756972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 828753600028393480) (lf 14161633475) (lf 14161633475)) (lf 16040943847) (lf 128651921014836))) (node (node (node (lf 106663500726406) (lf 900803496411463704) (lf 106663500726406) (lf 106663500726406)) (node (lf 15235080355) (lf 900822184887844922) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285802504204) (lf 972891878654083092) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 3195157)) (node (node (lf 1302663) (lf 8634031075386093895708) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8412670172889455689804) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307448473) (lf 7674737337554715590692) (lf 119311307448473) (lf 119311307448473)) (lf 3375437)) (node (node (lf 47832447049751) (lf 14630469672) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 101166210785318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449927751) (lf 3383707)) (node (node (lf 18143888236565) (lf 112155286831156) (lf 18143888236565) (lf 18143888236565)) (node (lf 125358554317000) (lf 7674737322161552801800) (lf 125358554317000) (lf 125358554317000)) (lf 1007699) (lf 1053944574500093963))) (node (node (node (lf 1122313) (lf 774704900767809564) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 116560715481146) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 999900282413105174) (lf 14027448523) (lf 14027448523)) (lf 3490077)) (node (node (lf 5436088337) (lf 819749693805658152) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 128656551526476) (lf 12819226791) (lf 12819226791)) (node (lf 122060489244826) (lf 972891879862042662) (lf 122060489244826) (lf 122060489244826)) (lf 3359063)) (node (node (lf 13745439023113) (lf 1026915279751774252) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325107) (lf 5903624711100845686792) (lf 12819325107) (lf 12819325107)) (lf 9076870067985174806694) (lf 1053928083772227612)) (node (node (lf 87971467526284) (lf 1026937269984591924) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035937878814244998) (lf 7305577262904345001996) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 958517) (lf 1053952273028038728))) (node (node (node (lf 106507) (lf 774704905868115996) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 1053958868151468096) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 999900282681540634) (lf 14027448525) (lf 14027448525)) (lf 3244337)) (node (node (lf 3422724115) (lf 1053942375476805672) (lf 3422724115) (lf 3422724115)) (node (lf 3959857203) (lf 126451891093590) (lf 3959857203) (lf 3959857203)) (node (lf 14967062734) (lf 118760007991358) (lf 14967062734) (lf 14967062734)) (lf 3211625)) (node (node (lf 119309428007061) (lf 954857684640202796) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015844126878) (lf 7674539163777948139528) (lf 105015844126878) (lf 105015844126878)) (lf 16040943819) (lf 918828887084204043)) (node (node (lf 10671579287) (lf 15301640244) (lf 10671579287) (lf 10671579287)) (node (lf 14564270217) (lf 972865489837752332) (lf 14564270217) (lf 14564270217)) (lf 1711434936395595868) (lf 1035953267681312868)))) (node (node (node (node (lf 286731) (lf 774702703086764056) (lf 286731) (lf 286731)) (node (lf 88521290514584) (lf 116560447045686) (lf 88521290514584) (lf 88521290514584)) (node (lf 1053955576194228418) (lf 828750302298767380) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3178765)) (node (node (lf 647185) (lf 10469507100) (lf 647185) (lf 647185)) (node (lf 128655344107682) (lf 13422477384) (lf 128655344107682) (lf 128655344107682)) (node (lf 1531287651155091476) (lf 972886381901168672) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3506497)) (node (node (lf 86321931657363) (lf 13690830888) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091735) (lf 666609718516678668) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772475619) (lf 999917877820375110) (lf 15772475619) (lf 15772475619)) (lf 3449251)) (node (node (lf 102814874558611) (lf 119858310889516) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369576643) (lf 828759097586614280) (lf 15369576643) (lf 15369576643)) (lf 16040911023) (lf 837769590141796359))) (node (node (node (lf 1409392645) (lf 918817894920978456) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338083) (lf 1053944574500143162) (lf 29140078338083) (lf 29140078338083)) (node (lf 114362968260748) (lf 7010456384819777716246) (lf 114362968260748) (lf 114362968260748)) (lf 3227927)) (node (node (lf 1695903) (lf 85769960734748) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 119311240331416) (lf 891813892429758502) (lf 119311240331416) (lf 119311240331416)) (lf 3539277)) (node (node (lf 84023517546408279848181766) (lf 15301640232) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 5534653800828964536328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029808136231) (lf 702645113813434392)) (node (node (lf 10478164982626875818004) (lf 524340) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687899719) (lf 972888579313844232) (lf 56630687899719) (lf 56630687899719)) (lf 679987) (lf 116557292929088))) (node (node (node (lf 40134926082057) (lf 900805692213231644) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 972888580253368342) (lf 13893198023) (lf 13893198023)) (lf 3195173)) (node (node (lf 11879456909) (lf 94566053412904) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 119860995244116) (lf 35737416622125) (lf 35737416622125)) (node (lf 761947) (lf 855785096081817648) (lf 761947) (lf 761947)) (lf 3391835)) (node (node (lf 88520954929301) (lf 6863008545114027376684) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 7305577260705321746440) (lf 35738356244535) (lf 35738356244535)) (lf 8121016393) (lf 109960223064104)) (node (node (lf 4228128799) (lf 14227767348) (lf 4228128799) (lf 4228128799)) (node (lf 5436416071) (lf 8191020978444014092300) (lf 5436416071) (lf 5436416071)) (lf 8121147447) (lf 1026932871938015243))) (node (node (node (lf 42333143932933) (lf 1035913683047710748) (lf 42333143932933) (lf 42333143932933)) (node (lf 2751782921) (lf 704576) (lf 2751782921) (lf 2751782921)) (node (lf 14027399313) (lf 972867690203217952) (lf 14027399313) (lf 14027399313)) (lf 3424565)) (node (node (lf 10403094675) (lf 126450682822696) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1026940569861783642) (lf 12282388643) (lf 12282388643)) (node (lf 14966964382) (lf 118760544862278) (lf 14966964382) (lf 14966964382)) (lf 3457387)) (node (node (lf 119309428007049) (lf 11543248940) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028272) (lf 7010483398720960593928) (lf 175926223028272) (lf 175926223028272)) (lf 7315742797) (lf 100059182432267)) (node (node (lf 14966579351) (lf 983092) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 7305658327697637818380) (lf 50033081294923) (lf 50033081294923)) (lf 3227907) (lf 15436144742)))) (node (node (node (node (lf 548899) (lf 6863008534118911098904) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 12214517814) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 828753600833699860) (lf 1679437) (lf 1679437)) (lf 3326221)) (node (node (lf 385055) (lf 109961632350236) (lf 385055) (lf 385055)) (node (lf 59926672416805) (lf 1026930674257133640) (lf 59926672416805) (lf 59926672416805)) (node (lf 118761551708308) (lf 999917875270238240) (lf 118761551708308) (lf 118761551708308)) (lf 3211591)) (node (node (lf 85772108734610) (lf 1053958868151468072) (lf 85772108734610) (lf 85772108734610)) (node (lf 135802102669463) (lf 738667312957390860) (lf 135802102669463) (lf 135802102669463)) (lf 15772442787) (lf 3219847)) (node (node (lf 120407194820755) (lf 126455380754476) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295867593) (lf 855785093397463048) (lf 14295867593) (lf 14295867593)) (lf 1958065) (lf 918834384642424843))) (node (node (node (lf 73735) (lf 954846691940007960) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 7822338323837052616762) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 7305631311597431685142) (lf 6376005711) (lf 6376005711)) (lf 3408153)) (node (node (lf 1140957193) (lf 1026906485001322524) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 981896877006602316) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 999900283486847014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293521)) (node (node (lf 100615985488019) (lf 128650914381864) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416630936) (lf 6493884492663606050824) (lf 12416630936) (lf 12416630936)) (lf 135805726941383) (lf 10201653272)) (node (node (lf 88521223397525) (lf 954875276826345524) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 5534689831825006821388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023603) (lf 1105984))) (node (node (node (lf 79791760605869319544422404) (lf 1035913683047612444) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875298467) (lf 1026930672914726976) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 7305631313796454940698) (lf 16040714439) (lf 16040714439)) (lf 3309863)) (node (node (lf 14026940553) (lf 8053489704) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 1053958869091172436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 761933) (lf 999900284157935664) (lf 761933) (lf 761933)) (lf 3375457)) (node (node (lf 101715094462601) (lf 8043600165833586163756) (lf 101715094462601) (lf 101715094462601)) (node (lf 96111964126363120197550110) (lf 8191020976244990836744) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8120999977) (lf 125353386082344)) (node (node (lf 6375596059) (lf 704564) (lf 6375596059) (lf 6375596059)) (node (lf 14027399367) (lf 972859992279531532) (lf 14027399367) (lf 14027399367)) (lf 16577773750) (lf 14227767303))) (node (node (node (lf 81000834017446539126980612) (lf 819740899860201500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670217) (lf 15301640256) (lf 3288670217) (lf 3288670217)) (node (lf 6107603027) (lf 972868789714862112) (lf 6107603027) (lf 6107603027)) (lf 3359031)) (node (node (lf 12013723795) (lf 981894675969933352) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 128657491050586) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520355475488) (lf 999910180299456586) (lf 193520355475488) (lf 193520355475488)) (lf 3260783)) (node (node (lf 7969822186296669536392) (lf 8412634126500250615852) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5033746499) (lf 972865489569316872) (lf 5033746499) (lf 5033746499)) (lf 7315497005) (lf 112159246352436)) (node (node (lf 4362346527) (lf 100061330014262) (lf 4362346527) (lf 4362346527)) (node (lf 99740291179273090748661770) (lf 909828289194442764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3318163) (lf 1106040)))) (node (node (node (node (lf 1597575) (lf 1026904284635594776) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 125356540198966) (lf 12013838499) (lf 12013838499)) (node (lf 59928551710733) (lf 999900282278887444) (lf 59928551710733) (lf 59928551710733)) (lf 3260687)) (node (node (lf 1187975) (lf 918820093944234012) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786243596) (lf 126457259802696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 65426780905495) (lf 828759099465662500) (lf 65426780905495) (lf 65426780905495)) (lf 3342663)) (node (node (lf 1237015) (lf 126450683002920) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 118756652048396) (lf 105015642742935) (lf 105015642742935)) (lf 15369789605) (lf 3441021)) (node (node (lf 981871590655615122) (lf 981884780365135924) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 116561924391106) (lf 118759604944904) (lf 116561924391106) (lf 116561924391106)) (lf 1007735) (lf 918836583665713163))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (node (lf 125355869642914) (lf 112162668904506) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 7305658333195195957270) (lf 7449731147) (lf 7449731147)) (lf 3277083)) (node (node (lf 2214731785) (lf 1053928082765594652) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1026932873280389196) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 7674737338654227218470) (lf 122610245066907) (lf 122610245066907)) (lf 3424597)) (node (node (lf 819742003801809030) (lf 94562295382060) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34638576115739) (lf 972854494452875272) (lf 34638576115739) (lf 34638576115739)) (lf 1108016365720846502) (lf 900805696441352220)) (node (node (lf 720662262378037388) (lf 1053954470104891444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486189767) (lf 6124985642184786214924) (lf 127007486189767) (lf 127007486189767)) (lf 135255098540210) (lf 109960223178824))) (node (node (node (lf 900803498022609030) (lf 774704901304713244) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 112158239719488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465229) (lf 828753601236353050) (lf 5436465229) (lf 5436465229)) (lf 3457325)) (node (node (lf 7674638256168252833928) (lf 918834384642424872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 14630469718) (lf 11879686289) (lf 11879686289)) (node (lf 6241755165) (lf 972891880533131312) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 101715631349909) (lf 100067101294636) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911309471) (lf 7674521149379438624776) (lf 105015911309471) (lf 105015911309471)) (lf 1925227) (lf 327691)) (node (node (lf 10805829787) (lf 14630469684) (lf 10805829787) (lf 10805829787)) (node (lf 114912455614601) (lf 7674539165976971395084) (lf 114912455614601) (lf 114912455614601)) (lf 1007675) (lf 704523))) (node (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772000419) (lf 983104) (lf 15772000419) (lf 15772000419)) (node (lf 14295916739) (lf 891813892027105312) (lf 14295916739) (lf 14295916739)) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 109959216431144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 130856380727406) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 50031738724379) (lf 8412670155297269645356) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859779) (lf 6493992579054663139336) (lf 1859779) (lf 1859779)) (lf 13503516619794991923246) (lf 119855827861556)) (node (node (lf 2214797329) (lf 8486403093894271664182) (lf 2214797329) (lf 2214797329)) (node (lf 129206509478091) (lf 7674737324360576057356) (lf 129206509478091) (lf 129206509478091)) (lf 3514795) (lf 8486204919017992585240))))) (node (node (node (node (node (lf 286725) (lf 83567179005976) (lf 286725) (lf 286725)) (node (lf 88521223381137) (lf 112162400469046) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314800843) (lf 828744804740546580) (lf 129207314800843) (lf 129207314800843)) (lf 3260681)) (node (node (lf 112161730035853) (lf 1026906483658850332) (lf 112161730035853) (lf 112161730035853)) (node (lf 102266259734690) (lf 954873080219074632) (lf 102266259734690) (lf 102266259734690)) (node (lf 1744981) (lf 7305766425083811184672) (lf 1744981) (lf 1744981)) (lf 3375425)) (node (node (lf 46732801187861) (lf 1035940071326973992) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 15436021862) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772459235) (lf 972891882009526342) (lf 15772459235) (lf 15772459235)) (lf 3375481)) (node (node (lf 87421711769747) (lf 11543429164) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 7305658325498614562824) (lf 15235375299) (lf 15235375299)) (lf 16040943823) (lf 9060679732))) (node (node (node (lf 872488965) (lf 109961363914776) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 954865381221597242) (lf 1466531) (lf 1466531)) (node (lf 14027432139) (lf 999917874464931860) (lf 14027432139) (lf 14027432139)) (lf 3227925)) (node (node (lf 1433735) (lf 954848890963263516) (lf 1433735) (lf 1433735)) (node (lf 96768634421388) (lf 8486457149184428113996) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564360392) (lf 972886382169604132) (lf 14564360392) (lf 14564360392)) (lf 3391821)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 101166210834470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449927719) (lf 85770966892555)) (node (node (lf 18143888236557) (lf 116553870213172) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 972886380290555912) (lf 1630279) (lf 1630279)) (lf 1007667) (lf 12483354682))) (node (node (node (lf 40133852209157) (lf 85765396955164) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239724199971) (lf 12482953274) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448519) (lf 8191210135125922136086) (lf 14027448519) (lf 14027448519)) (lf 3522845)) (node (node (lf 5436219409) (lf 94563771711528) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 13691191372) (lf 16040452263) (lf 16040452263)) (node (lf 122060489179290) (lf 8781587019075087368230) (lf 122060489179290) (lf 122060489179290)) (lf 3424599)) (node (node (lf 18143619768329) (lf 1053936877918650412) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325083) (lf 6124985639985762959368) (lf 12819325083) (lf 12819325083)) (lf 8121016421) (lf 10470088732)) (node (node (lf 1302559) (lf 1035944469373550644) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 7453151215494289850380) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023543) (lf 109960223457352))) (node (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 116556286296128) (lf 2751782949) (lf 2751782949)) (node (lf 14027448521) (lf 7674737332057157451802) (lf 14027448521) (lf 14027448521)) (lf 3309873)) (node (node (lf 5570207763) (lf 12214255656) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 15435874390) (lf 3959873587) (lf 3959873587)) (node (lf 122610177917086) (lf 999903583229689918) (lf 122610177917086) (lf 122610177917086)) (lf 3228009)) (node (node (lf 101715631349897) (lf 94563771875372) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015575691422) (lf 6125039683181291503624) (lf 105015575691422) (lf 105015575691422)) (lf 15772442827) (lf 954857684640038923)) (node (node (lf 12819095707) (lf 15435874356) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013001) (lf 972867688861040652) (lf 119311039013001) (lf 119311039013001)) (lf 3162371) (lf 15301927012)))) (node (node (node (node (lf 548875) (lf 94568200896536) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 981884780365398070) (lf 88521290514576) (lf 88521290514576)) (node (lf 1053962173398221003) (lf 7305631310497920057364) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3195149)) (node (node (lf 253963) (lf 7822320292945868685340) (lf 253963) (lf 253963)) (node (lf 128655344124066) (lf 981894677983346760) (lf 128655344124066) (lf 128655344124066)) (node (lf 14564368595) (lf 8191246169420499304480) (lf 14564368595) (lf 14564368595)) (lf 3522881)) (node (node (lf 117108257235091) (lf 116554004594728) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 666609718919331852) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007363) (lf 8781650087062056714310) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 120407060603027) (lf 8634103141776224976940) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295867587) (lf 7305703361494888349704) (lf 14295867587) (lf 14295867587)) (lf 131407411994831) (lf 837769590141796363))) (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 12482773050) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 972862191973908502) (lf 1695823) (lf 1695823)) (lf 3277079)) (node (node (lf 1695919) (lf 981870488727535644) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1035940071327055948) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 909828290939273254) (lf 1794139) (lf 1794139)) (lf 3178833)) (node (node (lf 84023517546408279781031942) (lf 1053968763756265512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 5682227753418909384712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407143526599) (lf 83571943735320)) (node (node (lf 10478164982626875817996) (lf 1026930672914726964) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98530627489893313900199942) (lf 972891877848776712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 111830139851395718072385586) (lf 9060401216))) (node (node (node (lf 79790579942186610048679940) (lf 918820090991149084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 1053944575440011322) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972619) (lf 972891878788300822) (lf 14966972619) (lf 14966972619)) (lf 3162407)) (node (node (lf 14026940557) (lf 11543085096) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 8634103163766457532500) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869909) (lf 909828291610361904) (lf 6241869909) (lf 6241869909)) (lf 3440987)) (node (node (lf 119307280507029) (lf 819749694476828716) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356244527) (lf 7453151213295266594824) (lf 35738356244527) (lf 35738356244527)) (lf 8121016361) (lf 112155286634507)) (node (node (lf 6375612447) (lf 119852807929908) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 8781316788803793485836) (lf 44535120453641) (lf 44535120453641)) (lf 7986798679) (lf 1026937272333533268))) (node (node (node (lf 42334217805837) (lf 1053928081825628188) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 1026940568519524416) (lf 26940786647049) (lf 26940786647049)) (node (lf 941365585509941392) (lf 6494001599448057430048) (lf 941365585509941392) (lf 941365585509941392)) (lf 3473717)) (node (node (lf 12013707411) (lf 8053588008) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (node (lf 122610177917086) (lf 999907981276201030) (lf 122610177917086) (lf 122610177917086)) (lf 3162479)) (node (node (lf 6789122479188201341064) (lf 109962706092076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223028256) (lf 7305631303900850290696) (lf 175926223028256) (lf 175926223028256)) (lf 7315742765) (lf 102258474123275)) (node (node (lf 14966841503) (lf 837769590544482358) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 7305703363693911605260) (lf 58829979623499) (lf 58829979623499)) (lf 3252619) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527091320773662916632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8634058111277509328950) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162635) (lf 891813891221798932) (lf 59928820162635) (lf 59928820162635)) (lf 3162383)) (node (node (lf 647199) (lf 7822338307344378200092) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 125357748158536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641470535) (lf 6494001601647080685604) (lf 52232641470535) (lf 52232641470535)) (lf 3227975)) (node (node (lf 116558434312338) (lf 116556286296104) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015642841255) (lf 101164466003980) (lf 105015642841255) (lf 105015642841255)) (lf 1876069) (lf 3375485)) (node (node (lf 120409073901723) (lf 1053936878858616876) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369609417) (lf 891813890416492552) (lf 15369609417) (lf 15369609417)) (lf 16040730801) (lf 100061329932299))) (node (node (node (lf 188423) (lf 83570937479192) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 8043699252721969889338) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 972865490508840982) (lf 7449747535) (lf 7449747535)) (lf 3162395)) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 119860458373196) (lf 1450159) (lf 1450159)) (node (lf 104576584825608357357895706) (lf 1071957877524906022) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3342673)) (node (node (lf 6715326495144419672198) (lf 15704342568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416630936) (lf 828739306377019400) (lf 12416630936) (lf 12416630936)) (lf 135805726941351) (lf 774704900767711243)) (node (node (lf 88521223397517) (lf 112155958018100) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 5682263784414951669772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859795) (lf 524299))) (node (node (node (lf 79791760605869320014209030) (lf 1053928081825529884) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 13422362688) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 972865490777276442) (lf 16040845519) (lf 16040845519)) (lf 3326247)) (node (node (lf 11879587985) (lf 426024) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 128657088397396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 761885) (lf 7305766433879904206896) (lf 761885) (lf 761885)) (lf 3408225)) (node (node (lf 119307280507017) (lf 8412535047308448284716) (lf 119307280507017) (lf 119307280507017)) (node (lf 11732417495893667069982) (lf 5903633718300100444168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 6778593321) (lf 126452897726504)) (node (node (lf 4228112407) (lf 1026940568519524404) (lf 4228112407) (lf 4228112407)) (node (lf 14564270279) (lf 828747003226963980) (lf 14564270279) (lf 14564270279)) (lf 206716307161204) (lf 14228185172))) (node (node (node (lf 81000834017453136398098442) (lf 8043600157037493141532) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550791341) (lf 15435874368) (lf 12550791341) (lf 12550791341)) (node (lf 6107619411) (lf 8191102054232423186464) (lf 6107619411) (lf 6107619411)) (lf 3359035)) (node (node (lf 14161207443) (lf 1026930672914726952) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 14630715482) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585318752055590944) (lf 118761215950928) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 8633995055385167888428) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630403) (lf 8191075019440519381000) (lf 1630403) (lf 1630403)) (lf 1957999) (lf 112155286732811)) (node (node (lf 2214830105) (lf 981884780365217846) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 118759604977676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935) (lf 983051)))) (node (node (node (node (lf 1335443) (lf 83570937298968) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 126456051843126) (lf 15235063971) (lf 15235063971)) (node (lf 59928820162573) (lf 7674737328758622568468) (lf 59928820162573) (lf 59928820162573)) (lf 3293455)) (node (node (lf 1302673) (lf 112160655638556) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 1053952272021405768) (lf 11879686309) (lf 11879686309)) (node (lf 12618104422856248672326) (lf 855785095276511268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162443)) (node (node (lf 30238650343447) (lf 8053768232) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 1071933685383413772) (lf 135802505322663) (lf 135802505322663)) (lf 15369781412) (lf 3473789)) (node (node (lf 981886983952629915) (lf 1026920777309929524) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125358017413314) (lf 999900281473581064) (lf 125358017413314) (lf 125358017413314)) (lf 974947) (lf 954865381221548043))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (node (lf 15302172834) (lf 8412670162993851039802) (lf 15302172834) (lf 15302172834)) (node (lf 6375989319) (lf 891813891356016662) (lf 6375989319) (lf 6375989319)) (lf 3326235)) (node (node (lf 3288473609) (lf 128653330300956) (lf 3288473609) (lf 3288473609)) (node (lf 1433767) (lf 125358016593996) (lf 1433767) (lf 1433767)) (node (lf 122610245001371) (lf 972886382303821862) (lf 122610245001371) (lf 122610245001371)) (lf 3473749)) (node (node (lf 819742003734659206) (lf 918828887084269612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414197357364863026) (lf 8190984947447971807240) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 1071983720075411622) (lf 1026906486007955484)) (node (node (lf 87971467575444) (lf 112158239719476) (lf 87971467575444) (lf 87971467575444)) (node (lf 127007486173379) (lf 6493920523659648335884) (lf 127007486173379) (lf 127007486173379)) (lf 991349) (lf 981894678989979720))) (node (node (node (lf 109960827576454) (lf 6715389547731715719196) (lf 109960827576454) (lf 109960827576454)) (node (lf 1035927981531652230) (lf 13690830912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436448841) (lf 855785094605422618) (lf 5436448841) (lf 5436448841)) (lf 3522861)) (node (node (lf 1204243) (lf 954863182198259752) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 1035953265466703958) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 891817192172601406) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 119307817394325) (lf 8486340038001930223660) (lf 119307817394325) (lf 119307817394325)) (node (lf 860289795624386718) (lf 972859992011096072) (lf 860289795624386718) (lf 860289795624386718)) (lf 13355992209000642732130) (lf 94561490010123)) (node (node (lf 10805829783) (lf 1035953265466703924) (lf 10805829783) (lf 10805829783)) (node (lf 119310502125705) (lf 972862191302819852) (lf 119310502125705) (lf 119310502125705)) (lf 1007725) (lf 1026940570868416602))) (node (node (node (lf 112711552966797) (lf 8412553052910864777244) (lf 112711552966797) (lf 112711552966797)) (node (lf 15772115117) (lf 8486421118188385828936) (lf 15772115117) (lf 15772115117)) (node (lf 14295916691) (lf 909828290536620064) (lf 14295916691) (lf 14295916691)) (lf 3244351)) (node (node (lf 1220629) (lf 13422362664) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1053967665184194660) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7674737351848366751806) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 50031738707987) (lf 8634031084182186917932) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 828752500516749320) (lf 13624729795) (lf 13624729795)) (lf 1648378493627121710) (lf 119852807651339)) (node (node (lf 4362346521) (lf 109963377180726) (lf 4362346521) (lf 4362346521)) (node (lf 120410282221763) (lf 972886380558991372) (lf 120410282221763) (lf 120410282221763)) (lf 3383707) (lf 8633778871607937433624))))))
set_option maxRecDepth 524288 in
private def p28231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77c09ec03f027939560648dbd807a36f26ffc1d300720bfc6ff43c980860f2233fcdc70cfd394e0f184ec9ca336fc341c6d30d051a8e34286a28c6f1c4c31b465580ca02e4149802f00e117ce00b85f30ca9393e0708143024d39360f48e1a9c9703b40124e4983be02c2723c219047d391609880fc8c3b0b0c2c8405f807a017a04dc61d0135390e06d8e41888e02c271fc4771a69386e06d864f889202c2316c64f00e9186e01a809b006a186c382862d1c36049a71ec3cf08c538ee14882d4892f125c6974d998d26180230bc09b1b32185a2fac03500d217d47114e398c721a5237bc6f7013538de06d8e348d431c543504e35856e02c2719c0350136185c389860100a6001c6d34e3185ba02c26e2c09b1b8a04a234bc09b0c2e186c38987050c021a5c0288009075d38be02082b9016138ae0e980671c5538b617f8dae9c5703a417f8ddc9c53009c03a461f8136187c713c6d30df2160270bc0bf0872385a711c431006a0dd47114e25806a388e1e783b09c4302fc21f85291c2d387e04d861b0c0a014a310c6210135387601a81470251386e17e82589c3318143594e1784ea0f442f7c0350bdd385630b809a9b4f369c12647018e361c042d74e13806a0994015804e9c2318143324e0f885611ba706c147017a09a41558dae9b9b0dac16c4daf806a36fc3698655049600440038dae9b7f00d430486311b991bde6df82508d031bdc340413b807e04ea34ec6850d39193e327809a9c170a8c704c21b0475186630c809a9c0f20cc1b84e05819a0b7a6dcc2191b71380e0ae83389c0318143084dff81d2049a25ac4cd08ee138425a4d9f8082367a6fec2bb06c937ee16783708cf31c6c33c4df98d6e1a1430a43c18086111c1bb83c09bef033415282de9beb0334152808090671c2c34547ff8ffe040408288a48fff20cc08387fe8be71b4c2f94df38bca1c2438d871880b7027c052805a9be300fc075813a8baf16fc23a84cf0bad17f62fe86c09b3f0ae46cf46d98db213d2366c71b0d991c2e386870a9bdf187c04d46bb8e361aea6f6c5c505ca0be233bc36d0bff17fc33b4deb85ca0bda6f4c1e706d117e62fc85e49bcf112c0584de588ae13aa6f1c0c90101194638286509bc3192c302c7050c09376601c82691bb1377e0a382029bbb00dc04d8dc5025d376e39286768cc70364108460f8c1e198c16a4dd98052013a6e1c7150c1d36966d282d49a5f16bc2f28d2f0dfd36fe6e186508c9f185c389860c8bef02e414982d48beb1a7404d85f70c4117a632786550bd217d4300869b1b7d375e30d809a8bdf026c30b861b0bd217bc30086971b7f36fc0294dd58e0a1a5a6e9c6550da61a6a6e8c37509360eda6e7c0e91b8137360278005024d372e30786638e2a198a6e4c445016137066e0809a9b8f1c143164dc58c5a370e382861a9b8318746ab81268ccf17d43334dbf80120ec2314c7130c5136f60a0805a9b7700dc01580bd028e368e027809b1b4618026dcc2c500820c2c12c463d8dee18f26d5cdab0c9d36de0e881269b6b1c4c3274db3807a016a31cc7150c7136c610d828e8d271c4c3494653813e0b7a317c62f0dee194a6d7c127009e36b63148dab8e261802312c7150c4936a62fa86549b4f195404d85f50c3d369604d86611b471c4c30b4da180820b146cfc21904b1018601e80609b3b010c1bb83c48e2f008c11d43638e2e17921b0c36301560d826c3cd870ced088e11182250b79175e24586c10bae17f62fe870e9b3703fc0b84d819b0219da335c71b0cd536662f486af08c5365e06c820e9b2307bc1b280af09d913de2f284f71b221c62343c6db0bfa1a341b745ff8bfe1a1a6cac1ff06dd364e34386758e4a19d26c8c71b0dad363e0fd836e9b1b081c6c44d8b83e6362608981be9b0f1c943344d5185f219b62f28d510cd936162df85d68607048c1814d838c861af638686bc8d731ae4365c7250d95360639287069aff035c16f46c58e4a1b126bec34905e20a226bdc6431af31c343364d778ba2048c2504d7585820a1a6b9c2bf051135c627986d98e161c3436c4d6f8b8611cc2444d6d80420e726b5c349043635a616082889acf00f4069805a9a770dfc69d4d65889a0dfc2094d63975e0f345d34001800e0004155824d1ac30b5432787130cc1357e04f80a309cd357605180ad0415356e02183c080bb00f4068815b00b9356634c8d578dee18ba6aac0a90049354e2f286df1aa31c3438e421f843a087c2de4d4f808611341e04d4d889e104a6a5c4570161352607884849a8f078c2734d45804204626a1c0d1007a059c02d4d4181a200f40b483e500b9084e04e80a5041d0836109809f041934fe055820e9a7b00f4069805e9a771134205420983c6082268dc3791a3513a6223804307aa0ddc1e144e589d202b42724d39807a03541f1805e9a6f00f406a83e300b9346e2138445081517ee2f2836d0e321c6c34445f98e3a17ec33687190bf21c2468d4d3589a2176c1f7856d1a6712cc698c5e50d9634be39287169a5b08841434d2b8bb613442ba8d298532349e2f2865d0dfa1c7a692c5db09a20fbc25c4d238a72345a690c4cd0969347e2db85b30a8214ec163825888ff16fc2e685d688fb11f423f80249a3b16fc68dc5d70b460bda68cc5dd05ce0d3419f4d1784420afc1304d15899a176c27084770965) (q (ReplayFast.packedGroup 6 0x1a421d86dc9ebf0ac40ed8dd69ebb02e40618b309eb7033415080849eb3079c1a3819a9eaf035c7aac1e101613d4e06b8f5183c602c27a7c2b7053e3d3610d82869e9703446d9468b86de1a24345866b0e1634727a4c5010a3537ce6f9847e9d5b3ab41d74f4781b2032c5e44f45804e10640394f4383a203a40c04e199c32118a7a0ce0100e13cfe36d871c9d1b02d40138d9708de068c7464f3d858202c279dcd1b178d3ce607080e9176d3cde2f586029b8b00dc6e24f358a1e3cce2e985bc9e63110429283b09e5f0794079813e9e3b113478e4f2d868e35d2795c6d70d761232794c0cd01093c9e6bc868a9e4b01fc0e24f2388e6122a790c0ed03353c7e16083669e3b0dfc1e146a58d4a108a78dc4291e330de41ce4f1785c619cc17b4f158d821c72789c47b09293c4626c84229e1f01fc0c881c28ac30d8c37485609e1b1c0c37685629e170dec1ce4f0983223c1e20184c89e0b3bdc2454f038a0e15a2780c40309853bfe322871c8d4b1ba43524efd8dae13ca77dc19109893be628580249def1b0477ac70f1b093bce35e848a9de30b041b24eef83fe13ea776c50b0a120092768c4d71da13bae23d84c29dd316cc2614e3185b638c2763c4cf1d8d20ce419836e9dcf044c24a41b1820e06c2356c6ad0cbe0a6a772c6ed0e053b8e1a5836e9dc3190c323870b1dbf17942ce8d849dbb0d8c76dc2e51bb60d0a76cc2e506853b5e10d82889dab1c2c3754ed39be63612765cecb0c853b460338065035f07ec0d74ecf896a3b2c3674ecd868619ec765c70b1b093b2628085629d8f11d425c4de985820d1c6f44ec580721a6c6ea8da91bae00341264ec380d210f436e4ec1819602c275fc37707ae356a75ec2751d770dd41e88eb9876236640294eb783c603643274eb5806e126c38c8d59025d3ace0168037016e3ac438a86290c193ac60d5807086ab0ab41b583549d5f14342b44683855a0dac6f7868306a93ab66cc80509d570794079819a9d5314942be4ea785760b7a120c5bd043e009428482409d4b075c17f81269d47066c0cf80fb098517ce2f9824c9d4306ec1064e5987ce018a28ac5151cb13a7e25784e69d3b112427643838a5e14d42de438187060e042de4dab9b5609326ffc2ff1bfe18bc1254e9b86fa0e7274cc21b047d3a5e328824a9d2b36ac1254e93807e07ac0584e919c0201ca747c4cd0dfd392601f8e489d1b10540394e8b815e11ba6a5c1ef1a953a262c380b09d0f0c8418c85bc9d0b114c1e44d4b8592352a741c6270c213a06312810a9cff0ddc2298d5a9cfb0b9419f4e7b8a3a16f273cc3e500c139de17e835e9ceb0bdc335868906d939ce223846e9ce30ddc6ad4e6f86ee0e72736c6dd0c42180434e80531cd700241d74d619ac20932734c49b025d399e369857e9ccb0ddc1e44e63803608ea730c66705b1397e22a80b09c9f0b241b24d539aa6146a721c6c90b5d38f63148db69c570cec1af4e29819e10ac0424e258bca3886347836e86fb0df41bd85bc9c3b013c6d68db69c2f10dc2314e1585920d9a706c0d102b636ca6e9c0d908dd374607581388c1f183c038432d828e36da192c3250b6a0cb26e6cdd30761186e020861a9b77110c2c0462d80ca18b26d3c0391b4d1bde01c86f69a43031c71e472580d2385a391c2ab1c4117d621c85f48bd300ec2f44721839636ea38fc2ad1b991c6e1588e2a8e3310ec6e847158396393a389c0431c851c360e58e1c8e0b072c70646fd8866389237dc0651c51014e01a8052809f00d40274055806a0152028c03500a1015e01a80568ac317642b045638bb2158a2afc5d90abd12de2ed84b68967176c259451b8b82146a0c0c0670301092e01c824a80eb019403a418380ce060a0c2c06703090ece01d83b2876300ec1d8407180ca01c21fac06907e90ebe01d83ae876f00ec1db43b580760ed2127c039049d094e01c8252849b00e4126425180720942097c037025d04a601b8128825700dc095412d806e04b2093c037024d0fce03483f280e70194039407780ca01da17cc5c505f10bee2e282fa891b170c246448b8b86122a17bc5c505ed0fde03483f6867f177419f44b98bb612e237cc5db1a410d0e2ee8342868317741a044898b861222363c70d0d8d1b7e38686de8ddf1c6c38c46a78e361a9a32cc71b0cb1190638d86408bdb1c142f646e78e0a1b9a313c7050c4d1b763898e148bcf1c4c2f3469f8e261bba348c7130d3d1a3e348868e8cfb1a4433e46738d2219ca32fc6910cbd191e34886468db71b7436d46d18dba1b42364c6dd0d911b0636e86c08d571b7435546458dba1912376c6fd0dd91aa637e86a88dc31bf437045f18e4a17c2374c7250dd11a1634286fa8d6f1a1435b46d38da61be22f5c7150bd5193638a864c8bcb1c8c2f2471d8e42179238cc7190bc91c0e38f85e48dff1c742f245af8e0616ba2f8c6ff0b5d005e2f880168bdb17b400b45eb8bd6005a2f3c5e7002d36de07480371b6d396e0e48e5a9cbb03246d94deb8b8a37aa25ac5db0969348e0208d2284b3010412c42618082098212ec04104b9096e020825a84bf010412f43c380860f0a09bc03f026d04fe01f813e80c700f40314139807e04e21e2c04307890f1e02183c69a9f0dfc6a74d178082345a72dc06701c606940c04e598a26009232ec6fd0cb9376605f8dd89caf) (ReplayFast.packedGroup 6 0x2a404e846f007a010c5d384a70fbe1d642a9839b0ea91f7e021803d00822e1c2ac855104d61fac5c785970a7d1cae01e8043174a2e5c3958ba702d62dbc2788ba88e5700f402183cb09562e9a2a1c2ff0e09123e1498074836b1cac24781b507a200f41e5801d073a124c054809d169a11bc5a841b5836a1cac00c90210fbe150c24781b50e560f4401e8415087e0294020803f006600645a88b41168e109c2158b4f06ea14a438c86950d420fcc25784b11686067480c81c48fbf1cac0da848f007a0f3c2a180a5013a13c48008b44891f06d43958543014a0274021848f0fbe307c2789001181d33161258c7d82820bf419a47df836a343c395448f8e560f2c2a184df015202742378427094e123c261839b182e1f7c2a987e0982f13843ed41b58086010401e8c17036a2e5c80885930eb214fc8124b638ce60bea0dacc17079631f401e854307a22d2c01e801d073a109c5cc842b082a0dd401e803f16b607640208b85087e029401980190a521c6434a86a107e612bc2588b63033a16640da8b8d1eba09ac7e84c7d807a1cac0218493202e2d2a60bc03d182e31f41e88b9a98fb150c60b803d0e560f3c5a5901509e22daa60bc72b0a86010c60b8ceb202a13c463e4c218b9636125c9c5fd09111cae2a1902f1726409c818872b014a0274805902c8e57409c39580431a0e40742788c8c8e57010401f83cf198a313c66e8fff0e552e4e817854318422e4a395c43f0066076424d872b1a0702fc13482ab0dba37143008005009d30861e883cb0152027423784150086010401f80330032308466d8c4b197e02fc0ec82690556109c2158d0317fe3d84013860d0c0201cc02781a3028204525c9d02f0a860f2c054809d08de010c020803f007a00cc5c98ba716be2e2c21f81d90a5209ac213842b175a2cf438c80b91fa140c6021903118420f3c6125031807a2d4a813c043204e33b41e78cf6a05f010c01e859920562d546b1502b87a240aa816c03d16ea13c45d7502b808600f46b1502985fa0d9a813c03d173940962a68756a04706447e64f919f2237b2687c4931a1d40862498165022d343e0b28d0ea03f13b45d9501d814a02748054b5587a6341a2a1c03d0a8640747f58b548fcb14a43f287eaa03b407419c901d0a8600f40b28feb176540761e5803d0a86403c5ce501b8a0a147a3f2c54d0aa61f92809c2b11c593ffe01f8c4f014a02740a081470422324a2a1c54320260f2c1e88fff0152029402184ed1a19150e1e88542984719ac17d4543815202940218c228a7f150c2d8853ea033029404e9000a027010c809901787a2305a80ac15f1995404e021901307a233b2809c3cb201d4046021804104da32b2807c493094d40361e98b969ff7042c24384a6984713b46114c5583563fea5eccbd918aa06a45f14bd9835606945ec500b82ba0842804c629024d401e021803f186a05146075005880615a25d4c03d00863fac5d444eb897e13aa801c3cb094d3fc67f58ff0a00305ac1084fff82ca12aa7b1c1d11ec53ff6384866b05ed2d861198dea965f2cbc59881a916c12cbe0d581a5165d301e052809d028208446034ffb80e63a0e741810a9ff31cac6e24ff7808600f41e68b96969b010c01e83cd16993fd626984f49d7300540038eb89fe7010c01e83cd16dd301e01f803d180d3fc6021803d1fdf0f341e98ba88493384c30082490db939d61718e749f1f3e3c17b4fed9c220b527f5c0a9014a13b27f4c03d1765301e3178c07169600fc01e8fe782862d6a603c03f0c5e00f45b5462f8c5e051c0a48c068c5f30340a28c30825f094c317812e9a1f006408b4ccb814a02741084cc19a1e33042928cca9a1f14a42938d0e9fcb06440df47318e6207fc3d54fe3808601041e8826d19793f865b3826b16d131be136827518dd3f7e14f82de96932d241368c129fbb3dfc6f64c9b808200f47ee8c9b04da2e027eec041007a099c1398b889fb709a41328c9c9fb3010c0208fd78a0a15027eac6070d320f3c1d7800900a13f4e2b285670a750d560e683549fa30aac76245e98bd209326c9cd9306dd3f3e1478fcd85d60d227e5c2171f930acc1264fc78192018a7e2c45507853f0e05680a302a608427e0c58f0a1a14ea7dfc0a3014216427dec4291f770de42054fb981ae083a7dbc2af0172375a25ec4bd03413ed611182589f6712c40c24fb1806e07646f74faf819606dc040414d829a04e27d6c39f0746124c1f44fab83ae04ba7d4c0c900bd3e267c4857c9f4f15d42104f838b42168c7c14fa583c23cf27d1c7030d5210927d0c3fd08593e7e1c68024853b15cc11882cf05393e762e2866c9f371bfc6bc82f69b5736ac0294f998b7e135c7694f979e7e13d22d7c5af0d8212227cac11303853e4e17c8f918ce61c446c24f8f8dc219ba7c6c2e305f13e2e21e861e9f131b4c6f74f87845e19b63368dea89670fbc25943038ba20c0a7c2c3ef0ac53e0e2458f8185f23dfe33986c29efb11ec2644f7b8dda157a75dc4391d753b96772855e9ef31774377433f8bba0cfa7bbc2e51aa1380601380511c021bea5eec1ab034a2f727bacf1509112f960d48be49ee70afc7b8c22104b53dbe6d681269edb0ae47b3433f8ade0d8c6ed833e9ed7089c11485bc9ed3345427086cd0dae13d27b3c21904b53d9601c82170bcd3d8e0748dc49ec3))) (q (q (ReplayFast.packedGroup 6 0xea603583cb003a0e7c20a80a9014a00f401983a916e62dc421c87df0fca2da47ae8b2f03b213b45bb47e5808601042cb853f0fc91f7e15582b316d2165c5bc424782d6050407083cb008200f4019801d0fbe01940168b4d17562e245b9843906ea072c0d580b7075210541ce848702162d4431186290bce091c38a4b4d87962d341cd900296db3cfc27d4b2f80660ea4016806b00ca038401e80191b820eac17f8dc316da01cc0d18f59165d0ea6016806501c2072c05b83a90eb11f7e0b5814101c20f2c05480a5008200f401987df168a2d3459c8b311666105459fc06908720dd40e58599166a030c1558b8b0756126c3508b3f16cb3a7c1f947df82d605040708041007a2eac5c48b7308720dd40e587df025218cc34e8529076d1f7e01e849b1fd62ec23e5cb410d1a01d40b58141036a038430480ff079602a404e8041007a00745cb87df073a102c24387cb17122dcc0e58b9917222d9415580c31676020c0df84bf176210fc24d8ff897331f7c1e5801d073e02a420687cb0a0e2e5c5a080a7007a2e6459d8df70a3d1f2e304845f0f96126c7f84b99879600743ef80a90d1a0e74243840b172e2d0403a816b028218240da803d174e2d925c7c5850a7d2d9601684af01c22dcc0e581ab0216188c31486370e5a060c5d884bf16c91f7e1e5868d172e2d0403a816b028206d40708609008200f4019841508522e945cc8ba717122dcc0e581ab016e1f7c1d4c6111b86371c1d5812901320ea45c74ba796821a3403a816b0fd63fca5cccb410d1a01d40b5803d17312e9601e8065079a2cea5cccb3b0fd62cc25cbc42716992e2e0e580c31b890eae31583ab0c312e1e17e8de896b700f400c81a3034a3d645b24b5181c21b743118ffa87570eac0944b3d890a16f259bc1ab034a2f7a346c60907a21a323d7c69f0b011cce0f984fa8d1b06d430480ff007e00f459b868d02e21ebc1d587328f5f2cdc01e81b501fe1a345ba8041171618241e580a9013a00cc3d78b87168a2eb459e8375171e105423747af807a2dd43f58bae8d1b1824815803d014a027459b820f079602a42378b43167a068c20a845b03e6407c0da802d01c2182424d872d0f5e18ac6e1862500e6042c05c84d306e213ec36d868c966f00f40da8143166e2dd203ac075036a03fc6034b378282332a03ac03d168201d47fb8b9a8bd705bc2554075836a00f401f8b4116b6038430483cb168a2cdc0168b51082a109c5cc843906ea01d43158b9703b23fac5cf407580ca010401e8b85014e00cc00d86a11b8617ac1fa82170aba2dfc1448291053e01d405c8b8c972f2d0401e81b5007e2d6c30480e101520294094849b09da2e7a5c7c02d00ca03840e58759016e18443068dc70bda1b74123812696a30f2c5a6c0a9013a11ba5a2c0a9013a383a5a0c3d10c111cb60ec872b893604a2304c72b036a00fc021872d187e05140208cad0c1200a41e580a9013a0f4c1368ceb08de10542158bf3016a013c3018dc300e6068c109472d8c121cac0218b41169a336c5a68609036a1cac5a88043079602a404e872d16892d465a883cb00862d545ff81450152029404e8043008232fc6ec86031b863a325c3c01d084e346c789839c96a3010c01f8c4a969b40643044b4588de2d525a0c043203216645aa472d88562d52304c72b036a010c396860918f62d045a28043079602a404e83d308de322a5a2c04316892d06021803f186a03840208c7301fe401c01483cb003a2f8c05a8b41169a18440388073052210547318c6b16a2384a5a6c04317c602d40208c7301fe401c014860504da013a5a0c04317c602d401f8c35008231cc07f9007014e02740d18bd91682321c0eb82b11c5a09947ef8c6a968300647ac4609836a010c01f872d186a03840208c7301fe1cac80380191bb218043148ea5190e2d040d186091eb22f62304c1b50e561cb40218b41034603fc803804118e637643048667055609a405f809d1c7602025a2c3d30856322a5a0c043007e30d407080ff200e01046398dd90c0618946e180bf00520f2c085848707a6322c021801d073a1054215807317c51cb65a08b450e5a1cac0da81490796010c020803f0fd632f46248cd91bb22d34683472d8fd61cb45a28b410e5606d407f803f008631240708149017a00a41e580a7013a007416f8f251fc6013c5a8c39d0c06121c740472d968a2d0439581b5029203fc01f803d0e5a05c439581b507961fac01f80431892010465e8149017a006c5a68e13194a2d3e14f823a969b03840a480290c0618947fd4b4596821cac0da8149017a0274021803f034606ac0d28b4d18922ff463381cb01020a8400c803f008631240208cbd19b22d141348e2d1eb233fa5a6c3d30e552d16021801905560ac47ac8cd68d93172c24f86c91de92d065a081cb0e5606d401f8043008230f40a480bd00520f2c054809d08de1054136804f0856180c5e98dc30eb12d0639581b5079602a404e846f16822d0c20a8149017a00a402180330b32164c136804f0c02180c6e1875917de300415584271d862fea5a1c0a9013a0f2c7074b41815202741e5846f0e56010c0da8041168210ac5f64b41807e010c0208c3d01c202a404e846f082a052405e802918aa121c2538cbe8fd713c47f8475983561d623efc02d0eb302dc0394755816e3152395c3cb0e56) (ReplayFast.packedGroup 6 0x2b4051859b053e35941f5820f18ce17146398cbf072e017c28f84fd0a0a3dcc45e8d07094e1fac11b81fb112908de3f58c6d1926323463a8b7504da08da683c4a70fd6295a65fc5c5197d31ce6398ad698cf26b44ee887318ce275265fcbff15a22bbc5718475197d31ce57a847518e5336e2e28cda99ff3c9c1b84cdb97fe29d266cc73f13af0de420947f188e61fc236ac6cb0da927465ff89d713a2319e0fd8f68947f28b4633473f947e1cfa62ac47318a9332e00d80a7051d28fe1fd83ff199622e403f81c3038213140788a3e99af02ac1084a3f98f6045c1028a3e99970ffc1fd88b9194b01fc0c7818b147e31ea64dced91b0e37aa51fc01b043638c415348b980fe09dc0c8827b1e1e070426280f1029a16cc2dd8a3f06923e940f0821100821ece1b3815d06551cfe39f84c50b6e1ecc64d83eb139a2b5c45c85c50f61326e39f87b3098a16dc2388c9b194a22e42e183eb17fe2b8c65fcb030fe222da652c3eb194a22e62138429117132962e18c1899371cfc262847118e627aa643c6790d12363a639c8bf020e31ca63dc28f014e00923f8c10718a91ece26284830fe21eca639cae9161231562e58f048fe309ec1ff80250b8a0fac03a87f117fe30fe3e483970fcd2b560fd8833906611fa3d9c4c504f6120c1ff8a2d07d600943d983970ee529966bc82f8947f02740124a2d8b7e170c4e5491583ba02c239fc4290e7d22f62ec8f0c8fff171456b87b197fe2b4239fc4270e7d1dce03a87728e7f13041ff83eb0e7e1ec43ff817b187a0b2c3e98a650b8a22f45ff88a1147e07ec17283710bfe0d0a45ecacf122a155456a47b18e7e13041ff87b10fff1ffc2d888b99172166c7a7851e917316541618db1054d1ffe7b5828f014e0adc01282a701f239ea3d8cc3f18923aac260817b07d60e845f28c730f62170c3ff8bff116e041c62a848d1fba28aa3ffc8b9138a1ffa45cc3330ba628b445e88b90a8e22ca516c10718aa12347ee8a2c98e70fac635c5c318cf27ac60ccbff13c91ec67b587b08fff1ffc5a2cc19181a13c460e49c582e60f940b747b1851e0adc6334779820e27223a2cb45054d1cfe1ff819904f61cfc3bc89c48e7f09ec0cc817b07fe1cfc1cb802500ea1dcc39e8c550f551cfe2e1827b033205ec1ff83eb004a1ec43d98c550e7e2ffc3a24c67847e0a9a4e4c48d1efe0bea4e2c0250f7701d43dd47d3938a27243e7c5c117fd1de61f58397004a1de43e987cf0b8a2ffa62ac107186a360c2464c3583f606b23d9c78117fe1e123d8c7b117fe1eca532c5c514c6299461a8a269897088415f828e9893028404f828f003e066a61fc0ed023130f674c82a6986b15ac6004bff8bb215ac5ff4c1f982230942788c26981f122c2d682f89803177476e4bff8a023c325fec2e51d992fee23f89a08ac317642b04bef8bb227aa5f6c1fb16d92f960ee820e97c716fc7704bdf88723af25ecc0c11fa92f4e0328fb685b3031c16c4baf80723d7a5d6c1d91d692eae2208ea897530ac46ff45f5886e3482247c0c10be900be017848e974f07547d94ba585763d5a5d0c02d1d611c7e061871e8e3300ec38c4b9983d2144a123c0cd048d1d660168758829b077c0a64b978ad63d225c8c1ef1c292e262698f228e2b00dc38a46fb816a1bea25ec1e909792e0615f8d2c96bb2d740424b7986f21032146c40f081a008c1c28efb05192dde0a98d5c96e30a24057840c96d314b42f44b678322131a5b2c0671db12d7605080a30512008c2064b5b88ae0b0c0584b5988a63afa5abc23505352d560c887ca96a3086412c4b4d8572097a5a2c01f047d1a5e34b8003001e3ab2127ceb9049d2d0e2e9832b168316e42a04b3f8a0e147a59dc14720252ce605f85e8966f16ec19545e99d7217a2598cd1d10e52cbe59b8be518ad2cb62e985050a751fae3f58d6290bb0a7c6b547eb87a22d52346c0270d1912f607d84bc8fcb032404147df843608f23e5c47b09891d560f48f208e8716f41be86e58a220092371c2211ae51a3605a8f41009d144e22784ea8803144c20085688c9b1934346885d0466218a346c22f046221aa326c84510a608d4423462381ae0842304c029017e013a2f9c2b904b508de21985290a32085c2ad86e50dc61b9c32686931b6a1acc1d8824d0012022c11b857508c5091e1508080836b14b47e440758c12091c03a83d1007e00f45af4075807e00f412380750c1206d41e8901916ad06d630483d1036a091c01f803d0be62cb40d581f30c1203fc0e287eb16ba00f401f804116b2010c2c9853f0a521d0a2f9c03d048e00fc5a187eb16b906de0db8082875711c424443a9899e11d4244424780ea0ce430481b500ea1a345a087cb048e05ac7f981b50c1201d43468b410f961fac123c3cb02d6050407080a7007a00cc00e824707420e7c243841507521d543ef8bab16e62cec03483750756022c0618b911bee2e0464d85290062085c2f943ab83960dd421c806901c2029c01e83ab172237dc5c08c9b0a5200c410b8f651b4e188c158810b16b62e821d5c1cb06ea10e403480a9014a00f401982ab17160eac24d86a116ca2ec23efc3cb028205ac123801d07521d541cf841501c202a4052803d00662d1459c8b3f16611d56020803d17122d1459943a9879600741cf84150742121c0708041007a00b41d4875516cd)) (q (ReplayFast.packedGroup 6 0x1c745b886c105d615344f385050ba60eac2de4d8389b6383c6c189eb12ee0a3445c856f17de2dc41758397136615344f385052036174c6b584c10b79360e45c894a98f3170c7ba497792ee2c244bb83eb16c62c0a4bbc977051a0fec45c8c791c2a3ae46c188be9cc708d44e8c9d108fd38ee11a82e31ffa361270acc7912ee0a3445c83fb1c2a15ac2ec84d31d95385675c88b71b07064426285bb06920b04144801b13d23e940df80ff09a6303a63cc9eb07d631ae5b189e4983338ec76a847e96e3170c4d085cd09a63b4a5b1c4d30a0215ac2e188bc96bb1c0c3708b96957703342cd49e980f607046c181c292ef25dc4f489e1161127a645c897709b6170c1f589e917fe041c2ec84db0b8626442b786ff0d7a2e2457049e992ee278626d8e0e92ef25dc4f5498f83e60dc24bbc4db0b860fac60c49758b8622ec2e48ed2927f08d445ac2e305ed229611a8b9690d32d8c2f24861a03614fc2cd8b2d1b3d1f4e115901a8f6711c40bd84c48ac315ac2b046eb8ade15b449f44fd80de108a146c8b907d62dc477984fd051a135c43482270dd62292113cb7116ba1b8c11346eb90c2228411a8e3b0dd61b7c5cb428d89a613f2113c28d0322070405780ad080a355426281c31afa089c2d98117029a1eca27ec8b916e23bcc27e87d310d22b5c1f587cf0bb217145ae88a10ac2298c14681910382179405781f30d1e0dbc1a58d7c90d322e45b88ef310d20a3420283a28fa713f445c8b711de61f4c56b85c507d622d23e9c3eb11722dc477984fd0fa522d62ec87cf154a25f42b08ef490df3c5c2f245a98b5215cc2b889768b53263c2ba8aba8ac315bc2b6897489fb22e45b88ef30dc639ec1f585a910de170c5848abd17fe22f42b088b509fa140c2bb819113d22bea437c5a911722dc47798b5d0dc60fac4378c6b13c23a344594c6b8322070c07f8c0e93c30fac2e18bff18f121be2e18e7b07d62fbc4f08947137a21bc2ba819103861c7426280ff0d8211c424549e18b8638547318bff0aee13f443589e1032227a62a285b3098916a645c8c6b16e23bcc1f589e916120fac2e18bff0b51349e693829a98d722e45b88ef307d631aa5b8c01f00422dc277ac06f0e3a1aac2114ef386f210346838d5498d731ac707c107181d37fe2698ef49173383c1fd83ff1bfe22e47798ef589ae22a2779c4d31bfd383e7078dff112f134c26b84d5112d3b860fd8e249dbb07ec1b84ecd8ada227a55ec56d0ad62af2765c5c30e3a3b4c36085a109113b262538cb29d87041c7c18c229bff08dc13d8eb906f237fa75ec1fb1c0d3ae6241819909893ad6222840c9d6319c433986c10bca169424549e19376278475289de9d5317147694ea58ada31b22d4c5d90b8a041c55f856d0b513a363e788bf020e2c24607cf83181d31e644d856d18f13a061758f349c2b38542b04e7b86fe11342064e639c2a22f2725c5bb069138562b687cf137527a64f187cf13d1383e0c884c509060e1413d8dff9aaa1032697c2e308ee34ba6ecca1908fe2bda633c3eb18cd3366199816e93a30b8c7fe47a996ca1ea23a2c74507d6274466c49278ab215344934cd98e8a1e1c1ca8cd91896359429f8aa11612154c2a68af88f0f1d143c38a3f04f601fc6b9cd731bb1308e6118d849bb311f424a8379022200926b9c379092600940c681c299b7173450a4ca586f2009263dc0ad06cd312624a83791c951e1e3a2839b0f0e0fac4e8c7cf13a222dc66d81fb15c63da457749d197fa26b44e8886a8f0f0fac53d88bf03f62bd47b48ae88e8b11ec1ff83fb098a1e1c652874497fb16fc2e089e28e8b11ec262878707f631246658bfd032a38d41cd84290e892ff623d84c50f0e05ec1ff83eb18f63dac1cd85c71bb22ff42e28bff1ae638b25fecb0917fa29426ecc3eb13d61f3c4f24d7397fa292a419c34d10651e1e1ff83eb0f0e357261fc0750f911e1e1ca87870a2e01d461f47c180ea1f1a3d5c0750f551e1e3c387c517fe01d43e047c580ea1f123c3c5bf0b8a1e1a6aec19904f600925c9c5cb1da5275e0f383648fff1b3477e47b182f63b6239fc021022d08de39f87b107d608dc4e689d70ffd08de39f82370f6235746b98dd913ae0fac2e18b931bfd37664eb83eb1aba170c70a4d739aba170c1f58bff13ae27926aeccd9189601fc6b283eb16122bd46b985c90a7e2c12696c01f034128fe00e8d5c8f631cfc11b8a3f04f634b46ec8e0f0f62398a703ce071b0935ce23a8d728f6317141f587b107d62e4e23a85c517fe2e4c6c285cb15c5398e1f58e2c9c7715ac7644e2d8b8a38565ff8b029c1f09ec69685c507d637fe5ff8aee9bb31cfc11b827b1a5a2c245808db18aaa24da6c3c2050161360e1038116947f09ec6968a3e9ae7361438486bb0d9a122c76380ff1ac705ec0e14d2d80fe0e446968d5d8152104a696c3910826009405180ad031a070c0e0810d042128fe1f58a3e9a431774687c5c51eed336622882c319b1275e683828f015e275a683c2290436147a66cc28f0046104a668c1e501e60672607cd850e1219ac35d8c0e8d73345435c8b88997f3b2c61a45a9917a1bfc2d48ef2991b0d2c6c74c798bb217145ff86ef117a22d4384859f1b0906ce0fd81b298eb3c542454c7399a231e42788cd498db140c45e42378e7e08dc66c4c2398461c2211bc45108ca) (ReplayFast.packedGroup 6 0x1f162e68a208f0f172c754459d935e16742d38f92880b10143c38c6a8c8726642b98b00880b140c4f58503046e2d543c3847b098a05ec75c87c5161211ec2628b55117e29ec0bd864301fe04047898b79080a2104252839e8c87135c51f8cbf134a190a3e2c37907321f14012827b07321f141bc80250a1611ec17885bd0b8e2c2453d88bf1b0a1c2432084d7158a29944cc4a3f89ae30d23c3c503046e0e541cd8786851b15cc146478796122c042a98aa08a07140c3c38c6a91eb133426a8ab48f0f23d44f6878715c201fc11b8503147e09ec6b94ae1846e23d42818ae0851b08d41464ae18b8a17641cd8b030ad6140457086ff133608d43c04ae1899a2bda457c5d30a2216f23c3c23711ea140c4578ae10f0e3c12786cd1515d53c1645785c50ad6176437f86df172e2bb611a823311992b8628188f5115e08dc3c38ae0915f133426b88ae95c308dc2e288f50a0617641f5839b15da2644266856f06c61b2c68a8ae09dfb279c2a689b29df337cc4d04ecd899a27726b4cd69069131ee0578c7a935f16fc4d74d5d8b7e3b4a47ac50311ea31aa55bc4cd09aa2ada4efc45f09e523d64ef82370a0621bc2668555072a154c47a49df8a06277c11b87870a06277c11b85bf0bb20fac1cd8aef132615bc1b186cb1a2a2b8a607c5c90b962b9a442c4cd1109277e11b84cd07362bba49ec6d91b091e0636f851a8a0708dc23d84c502f63ae45aa85030f02277c75289ed127a17142ec8ac70ada1c74322899b14fa2304532c06f035d277e11b839b0a0526ee26b888a8f03140c11b8781073608dc5aa8b70935f3aa437f89a58b4629923c0c503046e0e6c2818781046e2d547668e7b0bb226941bc840d088a11444308ea90b9222ea4d2c23716aa21ca3c0ce7b0a0617644d2878106f21034222845110c217642df86ff0e1629dc2e48d848f0316fc377868906f210342288780934b15bc2b6897b1d7224f24a2c5c9158124f65bc83791aaa167e28582390a3d140e11b85030b3e2d54460459f89ae167a454cd4f0a7d167e2cf886f87d61f3a39ec23516b9167e58185038a0608dc5aa873d0b3e0e544378553112921be5aa88b68e7b135c281459f89ae226c26a8c0e8a07140c39e83eb10de17642df859e90df15ac3f3c56f13251e060fd837105962de4222859a8e7b08dc5aa873d10e51d1605788a88e7b140c2b1823708f6131439e85bf0bb21bfc385847b1d720e5423f87450aa626ca3a2c781135e267c2a682eb1596277a39ec5630b7e05ec2ec83eb0e3a19143558745035e1f3c39e4745934a13f449e473d937601bc4a245038a0608dc23d84c516aa1d141ff84d71aba01d41ca873c8e8b140c11b8b550e89140e11b847b098a05ec5aa886f0a063a943f38a7c9d4b135c26a889c8fcf11ec4608abd0bb2171438e8645186a03fc080849517da2b1c421845f094a2a8a281c86f046e1f9c2814d65894a1252281c23716aa2dc42814d2f88a2166a44dc4d509ae226a281c5c50bb20fac28186ff0e161f3c636c47f14391f9e23d8eb916aa1f9a607c555109d1f9e3f38b7189aa135c44f4b6389aa2afa3f3c3eb0f9e171417583eb0fce3a94565c5d30e8521be11b8b5507d6270443989e509ba1f3a146c5c510dd08de11b828d15ad263e56684d115591ae62668d2e851b0a3468d828d046e1ae46358ad9046e0a346b28379082611444308ad3072e25b62a68a888d7308dc35c828d12da2b341f584cd0ad617642e286d18e3a1b4468a8aca92db08dc56847018596263a35cc23713991a2e2b986ee85eb0414611423785ea1ae414682371aca1a2c1bc8411082611942288861015e134c1f58af513d62c2445f8b0514f617246078d8501fe1c2438886cd0d1e3b1c0bd81bf0f6635f2345cb010bf3134c2e18af513d6266458485db0ae617e2281c56d0ad62afa17ac6b9051a2d8c11b837908263594228841108ca218405785c307d6134c5b882f513362c1c2b78c6c85eb134c1f58ef505ea17642e1859e85eb11d42ec85c307d615bc4ca896d10ce140c2e48c0f1b0a03fc38486cd0e023b1c17a817b1afa06fc1a581f30d153bd62ec898d15e215bc779c5c91d512dc61cb8b709c5b11d463c423789a608dc1468c6b86f21042633c55512492d8e5b183eb18d6134c71684d30f9e17642e189930ade167e754859f117917e611a85f896c70a345b184d3046d2d8e1f58b6318cd3b8e0828c0e98cf170c5778abf08ea34d42708ae28d733b8c633828d07d6041c57b86b915d53b8e4f08c669d4b1f3c55f8ea515f9319e14684db0346319a76ac5770b353a362e28f9a92ef3e0424648b98466233a454c0a3088a0b7c2cd47b383e63b8a2b1c56b0ade2512146c28d11721ecc2b18e151151158e3d988b907d6158c4bb4b319df2147a2b1c5c515ae260c56c85d90ade135c3818f990dda167c2b149778f6627324bac55512311ece45c828d12ee38543d985c310ce230445f84d30bb215bc2f286ff12ea19cc385901b04562cc270aceb907f6064426285bb06920b042148289038227a400d8fa496e327b42698b709b070bac536c5d306551ece45c8e15020e1ecc26d85c314f625b42ec856f0e3a1b045c48a6c8f67385445c8d83133607ec0838b0909b6170c2ec856f0bca1c7432386c1035a1ecc2454e159b0627b25b8cbef0b86252c4f589b30ade)))) (q (q (q (ReplayFast.packedGroup 6 0x28844ac497f8ae6190a4bac4cd133217042b9899c8f0f08a432f85f90ad613342ed87870ad620ba3c3c787130d251e2ed87871442254a417c5c1133908a64f5865f0bf208a42b584cd0b8227544178553072a26ca405c4cd128224ec270847708fe2ad4383870f02f61b1436d8d7709ea362c40548a58ad613342ed85c11df1197e11382291c5a0b3432f85f913722b742e585531d522a441ca8ab68a8b1b542a285010aa6146c77a839513f5146e2b9823505c60bdc33786e10a351f567c78b968a8b151471d8a168dd3151436a8d711d51197e1148e2d13b9190e2e082350dfe1b7c6bc82f70b56146a2fcc5f913da13342ed8b151e82190c0bd84cd0bb63d042e083630d9612d457546438b820d2453e899b06961794347865f1b2a2d5c421806b1f2917e658a8e2d15ed15162e585cd141d0b362b5864284532c542df822913723c9c4ba85f90ad61c0c37089af131a22944ee42818b7e15ac38186e10dde1c245fd8a21114a2572114cb150b7e089c11484d305022664321899d13d50a0658a822909a606442df85d90ad61bfc5ff86bd07d613245b3847109be251a114c1911ad208a400d86e306920d2c7908a690fb2260c3ea8ad712fe3064506835d059a135455689e905020fec2648b670b66114c6a585450a8e2b4a166c5d90b7e1f3c1b18e250bf6151c374820103ea0b347c58e1498332b5c0c882fd0b4232fc26383eb18312c5658a8f5d844e2c0a58ac99b162a2c226c6c5bb1b192c567a08ad909a627b411a8b149e8315cc2b589969be7031c23146d58ae6170436a899d846a25ca36ac6d51be6267279fc6910c19237e2aa88de8abf15dc2af46cf89c21b3a4bfc5730ad625fa799c6c50e0d122e7bf848a9e43007c79048b9846a22e2793c4d3099a2b32782c17b037d3b3e1798d68917322e44a54d2b845e0b3c6954e5f846a0b3c14c4e158a02157a6c6c1911c2a3bea4e1c4d3099a270a6b8c5db0bb22622698c7030a023dea31ac66b0c69349610380dc98f3010c72f46f9846a3e6a367c6cf0df12d7645a822f125129560c88f7c8b53117c52a45618ac216a21c0c38107912c562ec85c316b92b861638fb4956b172c7674ab3815a11ba207c445081d276e0ff8f968d9f1b3c35e83a8931f11dc2708d7692db1c5c1ce494789162b847cb47859eca13222d0cf1f06910b4616882cd013512de26a84d31369089e3c284b7044e168235fc5d91611089e0c886bf044e2acc2dd84c90fff0de4375c44f08191afe3ff838d0b760bc41798d55081a1322113c191044e131a2d0c785096e1aa42d08a2d0dd61afc4ed86d51726273a3e9c17b15691afe25b87850b42273435489468b431e142d086bf15ed1b461718d508d7f12dc35485c51e0a25e43e945a18f0a1afc36884b70d5225b42e289b9131e1684769498f92da26e463c46d1896e2b3235fc7850d7e12dc3548945135d1afe35f84b712e2176c2e286a915ae0fbc36846bf896e2ab2354c4d3131d108623a83ef08be122421086a90d7d2aa66b88d8492e325c42ba856d12fd25c6554856f12e1251e4d786eb8dd63d044a346f988ea1be2559c9d91ad12a160df81c3019602124cac96f0a9a26524ecc0230739274e2828f329373176458a49739dbe19cc17b85a70b463b4a4b6cab30ada15bc4b9491392da2a142ac891286030b8c2e683008f0b0e4468387848503006c14080b08f0b3d74793477d9ab614fa3bacc4319662e746698c830a863392363c5cd0b92287a25bc4b708f62d540c884c9089e376225bc39307361044363839909ca26e47af84b702f626f42558f171a221df43c283ef0ee926f60898d8d010a070a4dcc6c707320e6c25b817b0fff341c6b444b79ebe3cfc5f789b91366117c3ff89cf13a60fbc25b47ff89e61ffc36b894313b615d42df86ee937326e44db84771e7e26f44df8d250dd616fc69847ff896a13843ff46d58bb617644ec44b7899a13cc36a84b69ecb113c2764f5f93ba13844ea4f5d814e0a22692c9bd1a4a26e27abcf0d06923d260f081be9a4b12d469289b69e8315d44de4f3f89aa13344dc4f359e2e0d22793cf17004a3c860c68d689e2f0bc417980249e2b3614787c5cd0b9627d26a8c5c51aa13c360df81c301960842782c5db0bb22bca76fc7111dbd3bd626a84cd14051b1e3638e2d88f62d540c88e158992113c65f84ec9bb30e6c5bc46c78d8e0e6c4a2c9450ada2b162b7897a928b26642ba8ac48d8f1b1c1cd8ab715ee17142ed839907361c0c3548b09158e266c55183ef08be3e9a417c5db06c61b2c2708d15096a3e5c1f7817b03e6297c0df81ff022620ba3e9cac716120d8c1f786cb1e191b1e363839b07260e6455b85c50bb21bfc3858e2d0fa625143f18ef51c2a37624a2c5d90b8a0d8c36587030d520fbc211806b038605ec75485a109711f4e2e286ff0e16179433989450fa63472716c0ff0b3925164a28ea88d8f171458a8af5099a1c7436d839b07322b14550845f099a1b1c2794dcf806e373a4bcce2d0ada15bc4bc4e2d932e15d45614ab3931215d45594e1585d614142e985bd08fa09546bec5410a7a35ce22a8d5a997f02ac0f78d7c986b03fc7c94b158bb62bd2570c0ff156b07cc0df4a7b845e22d2510c5cd1d5126be2ed8e2c934b1bbc3448370844f3854113484180de2c52363c4e115d1127e24f86c70d9d) (ReplayFast.packedGroup 6 0x86c7a04fb7987e00927d3cd55004a11bc0538e2c9e37120c0c78abb1c531bac2644abb89861314206818f1aa908160c584c480f701ec102839b1e363e9c1138e29010a161455d4f5d8b6a3f6478b4f1b80f61c5c151807b04fe01e410283930736147c2db85b90a16362c23782a104ee38b26c5c0a91aaa305e4c289bd8222063407e81bf02a63d5a3e3c0750f8e1ef455a87be91871614781420580f6081438bcf3f044d081603f839d0a120a8c28f407b9eba406c7d488c3052238a4102807b07360e4c042809d013e028c06580cd1eee26142cd801f043a08642c28dd91b16068454289bd09220ce4457813f0ee901ee38b839d00f63c6c10288c3052238a47ae901b0a0a14847d4823b003608647db82df0b36162c05881c71ab635f42e9833319a633cc5ce8ced19660aac392471791860a447ae87172035230e7ae901b040a305c461839b0726021404e821b1309230e60b8e291eba141480d823b00460e7403d8fb705be230a7dbc023015e16346ad8860918708ec011821911863ece2d98d7c918708ec10c821d04563ea445788c29f4f0a8c80d42059eba406c253839b092608147148085013e028c066859b0b0a3764542823b003e068473a8eea840b129c249839307363d7480d807904720a941028f949f37174c7ccce630b793e562cd846f015e111c29f8b2d04b1081680d80790b16163411c84ab187e08127c7c9b313a227fa4e4c9ed13922b627aecf5d052238a47c7839b010a03342cd8f3f1f7d3e3e7ae82911e7e3e54066808505be0e4405784a7052238a41e18fa91f1d3e567ae82911c52166c1488f3f1f7e02141c88fc51c523ea42538f8f8fd63bce5448aa1153a26cc26985d90ade3bcc5514f8b953a153c47f4f838aea3e0626a842284c7098c5bf8fdb193134ae5638a7d13da24e457b85c51a553df61958f7b81ee16f27bbc0a1013e0d927bac4d31add3da61e6900c9ebb305c4cac99513353d062c4828691870ccc39e88c3118a27444664f3f8a0e382428f4f218b7e1b1c7694e6385da398a77cc041014e1f12766c315061216f24d7c13102e1098e13189ae982f0a8c60b4e7589ca11ec6c64e6385de009271dc44908dd38b62c8859a8e9b01d43a64e15858e096a6c6c4e50992062c27684570892166a681c0391a05362e23d84c903723c4a6b8c4d51ae1361e2a789369aef32d45cf8cd5188a1c146424d7188be13ea3e1c54f0f85349601282051a4a1162102c025016208140c381be9a4b13940c784c8982f2cfc60b80af1149305e03c82a100fe305c68ec46f0b3533261ce85090a3d32fe26984d5155910862b684209833311465a8cd5173e339c2a18c8484c709bc1318b84982f2cfc16188a59a0e0a3a405c5870b0a159413e827904fe141c2ae8291114a147c7a782a31015300660b87e297ff14a46644bfb97ee334c6798cb319da2e7405c8529004e2f7a405c25b0732068c4058f9f17f60ce42eb873d1a720f944a38cf306ea0f6467645d792722464499892511ae202408285c90bad2fee0de80b100b211b469241bd830e043410281bc914b161c2c2827d04f209fc2838bfb0b2a164c28f839304560a8c7e2825b072622944c2803d0fd61d343e1854f0f8d261623e802502221252452c493038a070c4c281dd02f6068400c80b1040e0ce439e88a5193623aa4cec99d11e12fee2c285070a3e08ac58a494797ee334c6798cf7017210642188946962b2c5449c8aa3171b15445834b1592262c541d489250a9e2bc258ac6c30d8219cc3878d1d15e726cc2ac88d6942f04cc0b84a0f948a37ac4e649fb94a6326c4f649e980fe10b2346cb9d0d1a2fda4e1c5c5180120ee1a6881a907320ec2708838935f32a47ed8b8c8d2f00ec34b499d91ce3464475499781de03c42de498b814602b41084989892a05ac0e2498580be081c0304975840e361a4adc1e106c91cf639e8ca904da2e324acc4a719da32cc6698bf719e633dc1e6826b083223ca4a3c3f51e7e01da452c9ed13ce153c46b480b8fea1d6c2a787ec8fcf17542de47e1875a33ba3e2c03f014a0d941924787890613123c0c34d1ce91cf6135827517091be62288fba8dd33bec5b3848108191b960c884c88dab0ce419246b98142027c1b3464385760d9a2a2c5d30a790a062ec8ad684530d740584227844e08a45808229044e0a0426685451c5a2bba2a2c4d30452089c56842818502176411482270fce0b3457142f189a62b42166c5bf17250a067ae8229850208a417582f10a8a190c16684cd142e398c4c442cd84520a0417885450c860bac1708227059a170476f867305ee08d46b889588c870bac17085bb03223bec264844f0dca03fc3e28f928a8b0bc41408f41132e1afc39e8af3099a190a178c9eb05030bc411482eb0e7a0a0436a86b9099a15144c646b98d721b5639e8ecd04520bac178873d05021b5440589428dab1cf4178822905d6229436a42818e7a3c9c14086b98e7a0bc42b5822905d60b8437489470ad617642e8c5c10df10a0639e82f10bb208a417589c305010bc64f685010ad6176411482eb0b820bc44ad89850ba2363435c898a85e327b458a85010ad6176411482f305e2170411a87810dfe133439e87e111ea0e3c012473d9b1a08a2372c1c308522de232fc50f0dc917e62b585d90b821cf2114c7870452197c4ba85f892b3)) (q (ReplayFast.packedGroup 6 0x71480d82390452081c7f98f94895b0ce419981130ba61d1429a4229843a017480d8239003a0e4c7ae822883431354166405d80ba007403d84ad0bae00640528ef90672380c08981a108f614d22ebc21d003a01ec1c9859f00ba11f40128111038607140c780f30a6a175c05782db1ba6102c2cd89bd0c39175e4eb825b064914d64c48338895b007402e84ad0f8201d43e1874c895b087403d83930b3e009408881c3031e12b41538d1d137a202c68d859a895b08741c9807b0b3e009408881c301f2063c0e281dd08fa0b7416d85990b2a188c2ea83c51a4a16f42838410845330fc210405d843a167c02e82eb04fe00741c982290842006404e8fa6884311f460b8024845300741c9821d0b3e017413f807b05ba0b6c2cc8595084208a405280a900ea1cc419c82111bb21ee463f8be108323202210c2eb16d611f41ae8d8b1e7908a608981c3038a0f140bd81910822139422c87c712e9017610e8c3f003a01ec1c9827704f634ac5b5401d843a017480d8239003a0e441148421046e166c23284270efa230c62542378b0a1634147422980ba00741c8821d203608e403d827f084209dc7ae8237085a119423585930efa010412c822916d508de1c882371a5e109c2098b990976166c1a489d31721108610e801d00ba16642568d4f13d1007602e8f191186087480d823900f6347480d839d06ee00742828f191e1635b411c8e81084212b413b82590a7e164c4ac44ad8b32165443044218666174c56583070a81017610e807b00ba10842568d2d0bae08e414f85350f7a164c2138f02895b087403d84ad0bae0a7c3de846b042206240f081c3069203bc08b44ad84fe0a9c2cc839113d208dc2278d4d17323fac7fc8ba51e69108602e821d00f6108469682390bae12b429ac28f0142335a256c21d00f6017419c84211a5a175c4c585351ba612b414881a30aba3c641ce8373128d1a360ee81a08a6b0a7c10e442180ba087403d827f0a6a08e4030829f1ee610840c881c3022e008478d4421867210822ebc1c5038203b408b4535854e35b428f81170b723d5c0e281890c45108625685d680bb087403d87bb0f8201743468d2d047208ac1c88025021a14d40e1405d8f76050410e829100f62a2c1538f7304561084253805d0a6b05ec4fd4421843a01ec5458f730f760504148827f0a6a129c02e819108412a2e10e829f19911efe7e48a7c8f77087454587bb00f61a3469687bd084e0e447b982390456050414884a700ba164c7818ccb004a063c58a47bd93d2166c69785650c391eee10e807b15161a34696823902820e4411582910346129c56d8e031cea2c52367c4651f411a360a0821d052201ec13f84a7169608e46c68f7300ba0e44367405d8346070c0e08e0300ba3f8c34646cf82f606440c680250f7601d43de86cf0f7d363614881a30b322b6c6c689e8969701ec10e827f0522068c1538f7305ba166402f89e91696363611b8b991c052a2e10e807b151634b411c8d8d1a3b3d3c14780a1015e0b0c68e4d8d9e163c647a789bd1b1a130a73ac18f1f6d34b628f8d070a0e28da545c141043a0a4403d81a304fe129c6648a8b15b6334c7b98cb304d61a3402f8fbf01aa166a56dcd3d1eda2e74346826d19652a2e03d8e0303221aa419982eb1d36171c6c287090d76244c24483a908e62b6c2a68a8a9a5737a41b381e103812fee285851e96d700940c68f3496972e74651868d04ca32ca579c10d1c8928de15382db051d26f64058f0292db07842d047459fb211f23a1c3150b7918be3178b6b1fce2d2a336c3ad15d5087610e866d187e1d0c3a2901b04560e6c51b8bfb128a16fc55b897315e51d0e1c985850e8625b4781466d9e7e089c528821d073634ac4a289bd127227b45638a530b8a08bc26a866c937b0e6c4a28d2d08f61d144de4a518bba17645284d2d8b7e26e455b8ed30b92279c499822f12e528f64e08deb147934ae800899a97f734ac4cd4b818bb617745244a3788f626f677584c903d239d416f84ec932b133426a8a368e8b3764228874492db0a1478b847d130a26f46524743a03616147e28b811151087610e8a2d1e7e089c35f8b0913da266c56c893914a615bc2698f868a6b134c26a8aaa850f34b4143428b9f7e166a120c1ef06910876145807b187e265480d850512da0e4410e823b04321d0c21684651a721df47d9823b04322d7c12088af0a6a129c1998bfaa003233c2ac896e8e87406c4b6823b043208745af822b0722141461f88a9084e3ecc3a189d30a6a0ccc7c784a719da0f3467b49959e7e2652716c0ab015a2acc7164d2f88ca34ba7ffc4d312313ff674e84c69c07070470181c29ff7134c26a8a589ff32cc40c781c085173cfc113828a9de716642164995932a3bcc7fbc5590a9a24ca3c3c18f0f0d0a2e15b828a85bf02bc16f4ff39e9e406a4b6c96d20352ace04f8ab29d4f079409c46538156194a61bcf771d4d0b7e05182de843b087411d45d7973a32cc66982690bad30260f280f3026d2d7e00f823a8843108456c4b5396be30445a9814718112dd6070812896bf2dd45af8149186d2dd60a1814516e910865848aa3158e108457b4ff185820a3a1c2c38508153f8e5ce8cd304d232ca516c5c514593f6e162825a9fab0b242c84fd1830e06fc0ef80fc9ec7126c7b14fc994a60d345114fc59e06) (ReplayFast.packedGroup 6 0x2162698cd9909f103261f480c91a5f10ac0414d2d83ae2dd2695c21b1949349620284c29a3b229c08288708193033c06483e89a2b174c197423d84fe0a1411e4d05932e009267fc327065607ac7be81388eab13243aa84c28ee7115c3b94cd988062d9a120c1e904812b2e7318aca987307440e481d518710b4e61f826f05a512ce23b84b299af16147574ccb99be14a46554cc9856209425b4c44116d1330e05a805299770b0c14746779a320d3433b4c9d993a09c41338ca8993b32741358c989823304465d85251985304629485271a09302e5e58c0b034e3042466c92b11aa08d446649e3845e08c44f1493b9276267c1178956927708cc118893a987f00ac61f4cb984ea015a647c02b00a132365ce81471885097e12f825b0626088a094c0e902513206074818298ef079c1a38ea2988f113c7dd4bd98396051c5ec42d39c220b4a616c1cd185930fe137804e986b0f541e04c0786ea10e41d84c01804e01425d1c44516f10d06173834096ab07b409e4b3981aa3962444c7fd03fe2222585c1df04212bfe1108ac3857e096249ecb51014236ca401cf0d03be06fa3ffc0f31d4d1fd606882108fdb027c03147e3889a0dfc1e447db9d8a0ec43ebc00f002a369a3e4c7c9104207dc44647c983fe07ec40147c589921ffc26245838886160a3dcc0bf1fda014a3dacd6f0bfb17f461047ad899a274428c8a208f571c1c61047a78b6e131426483870dd51e6e286853c8f23102426147898b8234c23b8c03f1e6a03cc012475b85562ce23a3caff0ae22b0a39cc28304ee089a39ac1dd03351c9e01a8e1e884300a407181a5017a060c21080508c9f035401e81ef0c9d1a0615f80b089f310e41ba83ae89eb0f5473f44f381c607240c1435983b239a2131c3e701aa38ea054cded1efe2e2203ac0bf00a500ce3c4803301521fd43ed82630672308438486bb00ea1f2425284f484c70d643cd8c210e1219ac2e58041007e00f417187b5116a3e4c11580ff180e1cd40b781f31c0e0b2c131875a86b3029c020803f0f8a0bac19540a9815200fc01e835902e207cc3fa87db0b963084384870f0d761b6c2798c011e2613d67ba87d689e713d449e84cd0fae3c4c3f14359814a027401f803d0e6a08445a940a98066006407f878906b213cc39a81150fea1f6c05480a509da00fc2e58f9118421e9c3878b550db630043f18fe918a213340a384f489e71f6c07f8041007e044c3a387f50b963e4c61082e105c61c443cd868f065e32343da43598fb603fc3eb8b890d821c3c3ed8c210fe90cd60c88e4a806700cc3fa421399da14a465940338f6a0cd460083350f1200cc0fd821280670cd43c4803309ae0cd43c482138b8e3614384867909be1dc43a340338b8e3614388868f06e21c3c36d84fb018e00cc1b782ad03b610d42d984df0e12190433c84f30dba1804262817b00ea00f430b835904261d1c0d78a3f020200b420f805116163aa21acc5b309be3bec2e38d850e221a3c1b78371055a076c21a80c700661c24320867909e6026c3408359069a1e9a1acc2ad03b63b641ac44f39da21c9a250c4d50ddd0cd619a80a9014a1f6c39c84ed0f6a0bf42e38d850e221a3c020803f007a1e24250836f06da07cc1658d77061e32e45d18705188d12862e38d850e1e1b6c3a6874709f20bf438386c50e1219e40a087710fc611dc55a84a103a236dc279862b069e1ee23b8c5b31df61e9c3d884c489e7361438786db0e0e1b1438486cd099a11dc55a8d1509e6128403384311b9d1ce63c4879b0ee2171c6c2870f0db61d3403a83350b6600fc01e82e30f923e4c39c80ff187e1f5a27cc7110d1e1c3c36d820109f2031c1b8447981c211e42504739807e00f42528ee704261ce40b882e318691dc63ed83350b8e16cc01f803d0ee21e443d582e30fda1eb42528ee70426366c7c947ed9b0a1c2435d803f007a2e2449e80ff0fd930fe7fa87ed83e6336219ac09d014a0844054804300820cd42e987ed0f6a13b439a81ff18ee14a46474335813a029410880a9066a1ed4276873503fe32120dac441042e06d260bc565081912d60be84b497fb041c7c6472982263592393c72716ca3bec3944be185c61df25ecc0bd04063784028493d89a624f25d0c4db09192d2e6568b15893632d256dcf3700a52a2e0218041007e27ee2e9807b0b720cba4dec2c31ed63f3a4c4c5391c290b6615782d88f8f050c3e3402f817200ba4acc0b71741251e2e28bfc829b03ac0a6424980720922461c2b51b75202e01b8dc08d07073434141b58a5a37340da47c783962dd2386c14717b20f3c6ab870d0026001475647c399fe37b2345c5c10d151f0626886fe8f7b041c6f647bb89b235ba3dcc6391e851e4e6bd8dec8efb04047c94773857a3d4a3a6c1fb09ae13d23a2cc1b173a05146214731861e16f229ac5b30b6a03f2256c5b90b620ca2210c6390c0508a629b85bc843b07bc1b2407b8ba6150202ecf170841007600e839b0452087402e901b047208ac00e839300f612b429a8731092626143b987c100ea274477c87928e63070c0e2898b03ba08446e982dd046e166a29ac07b043a007402e901b047212b411483930a0a14d477c85d78ba611f47cc453580ba406c11585350ee61f0403a89d10f2514d600e807b0226071402e85350b1616344ba4535803a017410e807b0226))) (q (q (ReplayFast.packedGroup 6 0x2940458bcf06ae0dfc1398bbb178208645a88f6d1f920c4c18382fd0a4214c45e285bd07a21a5c5e681e9176e0cb43198d570d3a181c72580510906002437e83b1179210e479d437f8eba2cac05e81c7015a0dfc5dd802b1c3a013c5db860103d218a45e68b7f09361c8679b8bc486ff022c5e78b2b017a2f0c7e48bc507a21a5c02b8bcd0c0207a4314832d176d0d5e0458bcf165602f45e181c701562efc156836b04ea0b4c17e8e611b7d0b4e595827517860dac15680bd16a22eec01582d3052208846918d1705122f1429085651d762f1a045cb2b017a2f0c0e380ab01160dfc5df827506ae1c7c17e866516a2181461f8bba86ff2cac05e837f176e07a45e6808b178602ac052872104e62eec5e0821916a21a5c7b68313060e2f1429985bd01f6392a390c7210ebb0bf457f472197862f3422180bd038e36fc36988c30a423db43ae872117750d5e05e836b04ea39441ab4fc9815614e47b34697817a071c1e8849b087e1a5c38682b5055a2f245e78597177d0dfe04581c71656019c1bf8bc50a4a11041e885ef1f9209cc10c8bba86ff08840458b2b1f9210dc21e8bc9178e0dfc05683d51ab53f260748067038e02ac30d408b815a027c05580a51656022c15a82af17862efc1108fa503d6079c5dc8bb5176e051c7d38bbb005609cc70e8fb785fa09627d3cd9f06ba3d3a79ec0431e793e86159842f0b013e6629c8ae49f0f07ac09f4b49991e2d245e14c8f855a0ad45df8bcf01b6112c717400f85fa011421980c1191e18043498db5001e093c7b98bbc849f0f441368529049d323e1e780c1028232e402b8c8f177e09b45dd8bbd0432367c1888f871769003e0a084331656030429083cf00761bf471183b5001e00240098bc700a2180430586290c6e1adc6098bb509363e545e68125089e1b742318415188e12bc25f84ed176e07bc0c2835317853e560a081271796072c0b58bb89f0f030415c83cd02820bf4185825b178614840eb8b4f1776323c30086930c521bf400981269eff373c0698db300be27140698f7b9b6605b45e5413b84b2007c09d4f6b9bc209cc5dd8bc10622367a242c041063616f41be80f708fa1212008c1d7006e0bfc0978dd71bba19440088252825f002c006812e9ebb2ed418e8bc29eaf03d47bd4f379d7e2f2a786c4ed17991f8e5e387e317893be60a081471dcf04dc5da4ee1893637e2769c693161e348c68b8bc50a420f441da4ead87b62f2a25ec1ef09d90da61a384bd03de0b041b48f730ba60c5c29985bc9d4f2f046dc8bba9d4715741474e81807a034c058419b8676068c0cd4e75839a0ab436e415182a22f0271bc2ab1c6e2efa734cf4705b310cc21a8bc505b22f3272cc2191c970df40124e399782389e1888bb49c3f13c45e64e1197961abc73c4e0797960f2c35780609c0714a41d84e0181a23d1c5958ddf04de00ac6f04df9827e2ed2327c43f0c9e2f326f9c1e10c45378606080529bbf0f3c6eccb2b1b9f35045e54dab8a423dca6bac31117812eae0ab8d36974716ec2d985210a4a0e045e24b4995fe2c3e1858bc0961b00e43108da70d4600541fb47af9bd22eda373c1c7039e3a745e646af82da2f0234fc0c7056609a41e78b688cc3109c5d1464f8866193c5e4457d855600e46d38def1b4a085436982910afa3cb46ba855d068a35a230bc5271692000c0068daa8ab701a42188e3285b3078c22984ec85af0b5c5e181d317322eda16bc44f0aca3f520fac2af018e10cc01d83cd0cc207d416c827504d609c45958bc1177a2eec6a18db917722f0c0e682d71e620dcc00783750c42185c5e3868509e210545d58bcd0aba1baa16bc66103ea0b641358bbd018e0abc16b82910d361b4c5d5855d0dc507d60fa827504d609c45958bc1177a2eec6a18db917720dac5e141f58a4a0f34157843303ea156c1d841f5855e14941e6843303ea0ed42adce270d3507d61578525086607d4379858083eb005400782af018e198416a82910a4a0f34219803b161a2c3c32886e7049a156c5de85730dc615745d586850d3e18843578df309aa07d42718f968cc3149415784330f5e198264bc13d18df2f04609c159179505566d9815517812fa603c81c494ef15cc2b8897a907729dc526834d143d208650e8a75069a292a40cc819107620825c1c0bd1bbd299e533888b020e26aa5bfc1470259089601182250a3e0e8a5bec455131214e401183c88d6302d470043f588c61ac435083f496930acc1368e3295cb11541e4491d95ca155448e4b359bf2118a3cdc5850f352cce00983ae90db21b4136826716fd21b664c827317091ff63fe88a3020a21b2428c851166a09ac599485184da09d45f4480798de3f823fcc8070ff1212e26984d710a1201e0ff81f710951fe640381fb0ff12d1e5a48c1304d62d1a5bdcb83192e2dec5c18c9716f937365068a45069a29a25c1c27104e6099c5c14b7b84d62dea6e0c575053534262ee8a3297632ec41e88d089b0311fc6c08d1898172cbc6054dbb82021672609c26d04ea304a6cdc5b50b7214ea212c06f0849366626b8ee0992f09b413a8273192d269626b85dd03f626925f6c4d717d92d062da8b408e331c6471c8ba69b1b17642b684dd0ddd228626b84d31141362e26b88b0910b135c4424d7b84f635de01281991e69351e25f8d46825703840954d658466) (ReplayFast.packedGroup 6 0x15945e347ed81220aa43edc01f04b51d0e04882a9003e096415a874317851a560488695025a024401082b51f322f3a3a1cb0f01211a5604882a90647007c12c409381220aa400f82590122024c5e782b50259024e04882a901be007c049844b08aa115c2288bc9178a2f345e3869504c20bf43958323176a126c1ac8d5909f10c8e00f809105521a5413080f301ee0c8c18e89bc8e570f3c7038b2a8d2b024c22a8bc508a22f1c1ba8457179a112c5e480910132037c01080190a420f341d886950c721cac19d8f17174e08a407d8bb68e570aa400f828e8d2f2eb45da40938552007c14782a900320244010801f1e2e024c144c25b045314c4114409380420cec04882a901be012407b848301f62ed42098bb7178e16442908539178a1c642778bcc81230aa400c801f00922ef41558bbf0122024c718828881272ef41588bc30122024c25e8bcc8bdb120c2774093977a0acc5e78565178e15741588bc301260d1c5db833b0122026406f84b1174e18fc35183f706ea1c82049cbbd00920ac47788bc281232ef41588bc3055201241b282b3179e11445e38455178a0dd422b8bcd00320aac5df82b117860264049809101be008419d8f17068e2edc2588ba70c7618fc6ea86a307ee157442e8bbb042e17b40158b2b1c0e380a342c2b3179e01242258e3682a307640ea81cf176a2edc5dc80f30092054409c46438a4e0acc136824d0cae1a147d0401b803e01246fc8521003608845de401b8d2e022c10a801b00920acc3218069178e0adc10d844d17763a040588b2b01ae09945dc824d028e36d43008e128c870acc01b8437011608540248dd70ca2094c17f864317851a5e00d81d90396075c5e68bb91786114c5d24633886e11045e487131789004e0eb803701161804349811d0016004c36e82b1055a2ef45df8f7f0d2e2caa303c1d7006e022c0a386310c66180430286930c52049c00580130c0e2f3c34bcb7d178a36ac37e463381160f4c028463183ae00dc0458003001200140158127177618cc6e38f6d0d3a148437e8bc50a722f3c303c437056a375a03ac26900e916060a0821087670bbc07b874284bf0b240eec04906cd04ee15e8de6811b054c331404980921cac5e2408b8182031434b404980922f240458bb503be2ee40f68e1e811701245e4843301162ef40e38bcb011a2ee4062813b09362f340f781e917862edc79c82b105fe019c4058141028e2cac1f287ec827701245e4808d177204ec5e181ef1c3d04ee0248bc9011a2ee421980c501162ef41588529002102360248bc90866022c5de8dcf03ba078c0f08b2b176e2f345e180c109361c6a024c13b01162ef4136808d017a2ee40ef81dd03c22ed45db8bc305fe012412f8ba90c62355c0038da90c0e0ecc2908cc88093023405f8bbf0092165c5e7408d811a022c5de826d038e1cac5e2852907a21f6c1588bc316fe16046d6805696ff07840f58bb9028e2ed2395c0ad1e6d185e13682b30c2d02360458bbd04da023439588c3979a10fc4618bc48e57022c5de81c703da07bc0f18bb50e562f0a59dc0a51795230e21d8bc71d5a353a395cb3b17711abe06180bf0d2f37645dc4581838e07ac0f381ef176a3ce43958bcc8767013c02a80c107a22f242748bc484bf077c0ee8bb51b6e2eda045c08b15fd05562cb8bc8811735d42c0808a825b2c3c5e1408b825a2f3c5da8b2b0092022c12f412d976a055404f80ab04420964096898905fa2f146de8b2b028e2ee40ee81e31e722f341d983588117022c5e543b38c661a74110825b131214845e2843f07a20dfa12fcbb903c22f0c0f18bcd03ba2edc0aa80ab0442096c12c812d0a420bf45e78db70c621b4c461408b965605540a3808b179e0884096408b9656051c05e81c7014a1d7412f8003000a00ac4058bbb055e022c7d38bbe84bf051c0aa875d017a071c12f804f00163dba12fc049006a05540e380bd0eba38746d18bb7056a079c5e14155813e0ecc5da869702aa097a34bc09f02821a5c6d98b2a8d2f0ecc5da80ab1782012c1888b50876702ac1d982fd0b022cac12f8049028e01345e78bb9009607740f182191ece3ce45e689890a422f141ac849b087e18cc34e83b48767027c055825904320ecc0a08db300962caa1d9c09f0766097a2c0c09f07673dec5e0435786662f0212fcb2b015609cc13a8bbb17822efc5a8831106162ed40458bb9053e35fa096c0ab04b626245e2825905fa14840e38bcb04be39e459583d106ae2f3421f8d75176a126c1bf8d5902590d5e0f681ef03c62ed40458bb884bf02ac12c8133176a097c24d8bcd03de078c5dc86af0115097e055825902662ed417e825b0a42071c09686331aae1a7430386af16560f4402a8009076504ee69c8b2a809709cc5dd404997822f2c05281410156012c5de8049176a0c4409d40a5888210dc21e8bc517922f1c1ed8d4e8097149c13682b3038e012c5da81df177202f430b83cb07a20f4c5e283c11791012e15981471772078c0f08bcd17860bfc12886570d0a230a024c1471772078c5e6844317822f2c01b83570182012c5e480a504be1bcc6ea837f009223fc1ed8bc486ff126c1da435783c22f0c15a81e3179a110c0ee8bb700ce071c31086851b56160212fc1e117860ad40f18bcd08861604052c0ad015614845d1825e81172cac05e8bc30156)) (q (ReplayFast.packedGroup 6 0x2cac6e78bb906b22f3c1aa8dc50827050473c8bca86ab007c0348bc706aa0ede2b28cba86b31abc01c8bb503b21d745e2849b012214b4135809286ab01345db875d178a00e45da80df06760d1c5e182ff06b219fc1aa409b8d5e00e45da81d90eba2f1424d804d176e0244010801f04d2024c2968bcf013601a45e382c3075f11442b2828f0332104a04dc039176a02440ec8bc10eba2f1424d80df1b8a31f46ee40939d8a1f5c1db404d812601345e7809b177a00e45da81d100ce1d745e2809101be006402482bd047a0ebc0588e8101ae036c5958bb91792051c2198f6310162f3417e8b3a875f01345e78039176a0744033875d178a00dc048842f08a2115c2258621178e2f345e4869d06ea126c39583ae812700e45da809b177a024c17f8bc305fa1a540ee4093977e1a5404d8bbd0eba2f1401c8bb5003201240498bc30a8610bc219864f01623d1c59587051771150e5df86af009a2f3c01c8bb503a2019c3ae8bc50122037c0248ddd09362f340c0c45709d9024e34a86af009a2f3c04d8bbd00722ed40e880670eba2f1401b80910032007c02485430c321c6c0c086390d42126c19d8bcd01260a3c058855d0aca2f1c1ba83f7095e357a2a1c75d178a00e45da8019009210bc21980b1179203547a38b2b0a862ee234ac6d3009b026c5de8039176a1a5437a8bbf0d5e013417f871985822f0a37ac2b70d2b1d745e2809b177a14b401c8bb501be006402486950dea02cc04584ef01622f2417f8449088a2f0c5e68bc71c561c6237ac039176a026c5de804d05fe2f0c34a81dc809b1d745e2844100722ed40e8809100ce00dc310869d1bde36a404d8bbd0a5a037c40586f704a609ac00a8bbf07620f2c0268d3d16551a563ae8bc50882026c5de852d00722ed40e88067006e024406f801900920bf42778def0c42377437b8da90d3a126c1358253179a2efc00a8e1b07620f345e444ef8eba2f1401c8bb501be006402480b3011602c45e48449088a2f345d68bc681370afc3ed801f01360b14169cb0f04b1060601c8bb500ce074406f80911016050401b86190c721a0c0c08bb90346083204dc17b0eba2f1401c8bb5003201244de82c7047a026c217843301622f247a3869501b603545dc8601177e2cac314832d028e0bf4169409b80721d740bd89bd058e08f42988bb503a2019c5e280370122037c0108019003e012404d8d570dea0d645e6845709de120c7cd8258937b14d46cd853b0b6e03f23aec039176a26f43ae8bbd05fe2f0c17e80491e3d1d763ae89bc96770bfc5c88bc2961b051c5dc4ae58fda0f124dec021179626f41eb83c4937b26f42298bcd00722ed421781d9088e2f2404580df012211345e380691796202c0a083bd095526f60108d5b0fdb0f5c5e547e384d201d4003824a8e8714e42cd46f5803e3eda0fccb3b179d00e60fc80390da70b0c5e7403983f200e427ac2b7177d00e601c8bbd057e07e201cc26b0d5e1b4c0fc80f3176e019c04884f5179a110c37a8b2b1b9e2ee401c86af1bde199c160871f178513d63a1843708822f2427a8bc48e8700e435786d303f203cc5db8067012237bc33382c117861bd45958dcf0e3e2ee237ac6d301e62edc033809103f202bc01080490dea2f1429686f705fa325a37ac3c91ab614841e58e328da707e405780a101e62edc00c804903aa07240e98bcd17722f0c6a58dcf174a0b145e78b2b177e2ef421e8bc50d3e2f240468bca887b012479e43239bbe2da459541f983f22f0c0248367061a2f02049c42f01be007c22a845708a22f145e68bc709622e9c1ba809283f30c8c5de803901e62edc03380f50122007c1a581d303f208f421e842f08aa115c2288621178a2f345e386a309620dd43f183f6887b07e411e80f3176e074c1a58323177a019c07b80f50122007c024843d0a420e0c5e285830e8613b42ae8565179a2f1c21f84b11619160e024826b04da2efc7408b2a887b07e4079834b01ea007c21e8bc70aca1d0a21ec02103f210f45728bc5047a03cc5db80670122074c1918bbd0072160c31086a306ea1644024855d1d3e0fda21ec1f9047a03cc5db80670122074c1918bbd0072008407a80f70b061884351834b003e2f343698bc709621d0c2ae83f706ea10f2369c565098a104a2c1c9bd179a10fc21ecae5178908f600c80490166022c058844b179107e60798bb703a60d2c1918bbd01ea024406f8019003e01245e7823d0166022c0588bc9088e11245e28bcd0a5a2f2c0fc86f50b0507e60458bc908922f342228bc7096218f40c181a303f22ddc5dc423d979e1fb40798bb700ce02440e98323177a00e421e8def0da608f45e68527069603d40798091003e160e2c187e38aba1d0a11ec43d00423a145e28bc1047a304c5aa423d86462ef4296803901e62edc033809103a637bc6d4834b01ee03d400f82fd062a094c37b85bd042e09ac7e78bbb177e141c11e8f4e887b110421e87e28fdb2f3c1918bbd007203cc02487ed16fe10bc2218f0c96ff15742908bcf176e074c03380911f1126f602484ec8fdb03cc1a580f5003e1d0e1a4828e864735d4191409387ee0cec75140918552007c048809304b11a565e48f4701b603545dc8bbf1656051c1e88cb881271d0c5e78695178a024c04880df00920bf417787ed0a42163c11480f709062ed42778bcd175a) (ReplayFast.packedGroup 6 0x667088b2b002200641368273177a2eec5e08d9f04320c4c1838e4a803300645e7804900362ef41918e348037049400c8bcf1c222cac0248e2f085e006c5e28d9b01162f24222844916922f1c5e680551b3e2eec06983588123050409b40559c222cac1ba80910d3a182c03483d10092174c12f82890bde015405e81410c462ee2045c01101160d645dd8d9f0432174c725401b857200440248713077e2f246aa8255003504967088b2b024a2ef409d8f6d1776093c1ac82531789088e111825a86b3384459583d1005610bc00880491d76014c5e38601089e1a4c5e683b506fe38e4770412580322f3c7088b2b00920acc19180b1024a0d645e2844105ad0d665e5837707ae0f0a191c2b31c222cac02480af085e093c16b8bc50e26114c2268bc9179a2f1c1e9855b0c8607540ed8bb717860d1c7a7821717750b5e1e885e8849f38440698b2a80333844595804900320af45e480b1011610bc22a845108ae2f145e38bcd1c4601a434d8dd51b520b5c1888ebb00562eec7b6824f17790c467088b2b04da09cc5de8f6d17750b5e0248019179238445958451178e11545e28e230d3a182c34d8da91baa01a422b8bcd085e0f4c04582bd049e2ef429b82891ed601445da814105a7188c58642899c222cac008800500562eec6cf82191c960bf418d8696849f38445958049175e093c8148bc284cb01242788f0c84c30abc6eb425f83b2076c7ae425386ee2b9211ec4531cc904ee0248e2f169a035c5dc80db179204be5e082fd06220c2c5da8607178504b609c8bb481a702f45dc80d3179605ac5e040d3809202f45dc80b30421026e1f0846e81270a9c796409187a23cc2026c1cf1ec100e600a88c28033036c09d4015809210bc27640118eba2f140268bb7002210fc21c8bcd17322f1a008c04d176e00e45da809101be0064024809b179a00540088093179e097c22b80b101a62f247a38e4d01aa2ee45df8b2b028e2e2a069c12d01a62ee2096c23d0022024c5e7825f01362f340978015025a2ef43ae8bc500722ed401b80910032373c3b98ddf16562efc73682530d361a746d4860b0fc6047c02b42538eba2f140968bbd1bbe00640498bcf01362f343b98bbf047a373c595875b0a4200e45da8091006e0054008812f04be39b427c82d7178d08f60498bcf025a2ef404d8bcd0032034c5dc8dcf0ee62cac1348bbe81a700440498bcf04be026c5e6812f002a1d745e28039176a024406f81cb0e1a37142098b2a8127026c5e68011025e00540268bb70eba2f1401c8bb50122037c00c8049047a2efc7268bc901262ee40e5870d16563a04069844f1b662f1c0a080691b89024e049801101362f3400c823d177e04b45de8dcf1ea62cac16f8265053e2eea049c01101362f3400c804d176e08f45df8e4d17921d745e2812d177a14b4097801500722ed4048809303962ee46e78322847b1d745e2812d177a14b404d8bcd002204bc00a8039176a024400c826b0126072c5dc8dcf1d6e2cac34f8bc8802300540968bbd0eba2f1401c8bb5012204941618bcf0a5a004438c41258d5e13d200ac09b179a005435784f5025d00563ae8bc500722ed40968bbd01362f340268bb701be006400a81cb024a2ee46e78513165613bc5e78bc70a5a0dd411e8eb717921a7c37e8bbf0d323d4c6ab898b1f2a2f0211ec0af1ca5005611e8bc30582005417e823d03ba2f0a00ac75d178a04b45de809b002a2f3211ec75d178a00e45da812d177a026c5e682ff002b08f400a8bcf04be115c2948091025a2ef42c186f6802b08f40968bbd01362f340268bb70eba2f1401c8bb5006e024406f80190a5a09846eb880b0dee3754328814104d6094c5df80151c9a0ec45e483cf1ace2caa130c09b179a01345db8019009201a45e3844f097e357c058423d81362f340268bb7009202bc11e806909d62f1a11ec2b7177e04b45de8039176a00dc0488dd70ca21b4c3ae8bc5012214b41358250825b0afc04d8bcd009204b40c08bce825b098411e875d178a00e45da80df003e0ebc59583cf0fb614841da86991aae096417e8fab0259098611e809b179a01345db875d178a00e45da8091003e09840908289179e0ebc5958147177213bc5e38359091d0a260268bb701f603e400f828884c308f404d8bcd025e01345db80fb01f200e45da809101be007c1698b2b1b9e2ee40e583af179e08a412f826105fa202a1d7c75d178a00e47bf81f5177d0b4e01c8bb501362f34097809101be007c1d7861b03ae2f0c00f82d28a27115c72944ef889e351a1d7c09b179a01345db804900d2144c5e3423d81362f34097804d176e00e45da809101be006400f804917923adc2248bb90162072c06a8b2b028e139c25f8bc700d2186a097c019009202cc04580b108922f2204dc09b177a007c097823d0d5e2efc15c84ef06b3148412d423d8eba2f1406f8039176a04bc0ec849b01221f746ee412f81362ef417e801f1585026e01c8bb501360bfc1ac8bc28137026c5df875d178a08f45e7852d056e00e45da81d90936024406f84ef025e37721acc09b177e0adc024902886ab0504311423d81362efc15e823d04bf01345db8021003e01a41d78bc6847b026c5df82bd047a00e45da81d90eba2f1424d809101be377417e82ff04be2f0a04dc039176a07643ae8bc50936024406f86af0136))))) (q (q (q (ReplayFast.packedGroup 6 0x110c38f8bcd06d22f0a006c0d3178a10d421b8bcd179e14e411e400b801e02840698bc50432096c29c81f8800700540068bbd000600165878e11165636840254003801a2ef400a800302822f041858330800700140928bb503a22edc00a800d177a000c01f800b062e0c7c00c822101250066007809d00223962005c005024a2ed40e88bb71bd20052002c015001a2ef40018125176a003c0598e11165600d46d180050056202c5dd82fd014d000e0928bb5001e02cc0508e1116560124033808f0006002c5db804f068e18043148e77024d00367088b2b008e2eec10b800f0166005402180190c0236d412582fd001a09340928bb500a637a412481d1176d00360238bbb042e010c00c86011b6a092c00a800f016638445958035023e003436e4019808e2eec7088b2b0056010c0928bb5001e02cc051804f1796051c5dc8f470032006a023c043001e027400880470116180404886570ca236a434e812100d234ac5e341219c222cac0078125176a051c5dc8f47179602cc01a8dd71f6204845e68b59178a0f3c73580188123010c0078125176a38445958047028e2ee47a3808b0c0202446628bc081233844595800f013a004410a8007004a00641bb8bc4811700547088b2b024a2ed4021800f016600d46da800d0dba07445db83471eed0036033800d176e2e1c1254047808600540928bb5001e02840248053008e07445db834706c9011e0238bbf008604945da800f0166028c7088b2b006a1b746eb8da31a061804328800700ae09341e583ad0a420f1c5e24053824a2ed400780b31c222cac033808f176e2e1c6d74047808600540928bb5001e02cc7088b2b01ae2ee40e58daf05fa00fc03387ae807f04945da800f01ae2ee40e580db179202cc0518e11165600d436e8601007e015a021c00f014602842c1403f879e1c8200dcebf178900560928bb5001e02cc7088b2b1786075c00a8bbf01ae2ee40a3801b007e2ef200ac0151c222cac021826f04d202445dd82191779010e00780b31c222cac01a8125176a2f0c0eb808b1bae19446e386dd0c9218040518053177a0bfc80986f70fc6010c2908047003239945e24053802a3844595805300562eec053c219001e0296050825880a700540928bb51786075c7088b2b006a003c059808b0dba180405080110092368c77c8bb91e8e2d440298bba8117003c04e801100d22f1c0458d2b1775024600780a11c222cac13482591779022e00a8125176a2f0c7088b2b04de006c5de82ff0e95006e57f8015978600545de801b002208840348bc7001e027465240539c222cac137800f01660f4c0294075824e36b461f401b85fa04945da81d7001e02cc7088b2b006a1b746eb86491b8e006c021c125176a075c00780b31c222cac01a801100922f247a380db17722efc196836b0d062edc0cd8b82803704945da81d71c222cac00780b3013a004400d8bbf17820c1c1898e59177600ac13783d30e4d006e0078e111656035c00d4015824a2ed45e181d7001e02cc7088b2b002a00fe1369012802b0bf40928bb51786075c00780b3014638445958bcb028e2ee47a380d7177e09a475f8bc5079e029c001800d1d2a01d2007c08b178a0054007845302a22f32007c08b178a00540078bb503ae10f45e1400f81162f14007803f177a0aac7088b2b04d20044024813f02720bf40a080430c0236d412885211cc9010e0458bc51c222cac007803f177a09a43578057079639c200ac08b178a0ddc0458bc50122356c048801501162f147088b2b001e00fc5de82690d5e11542268bcf178e01a41e28521008615f45e1409181161fb45e24043802a003c01f8bbd0556384459582690d5e00d400880491b4e1bdc00382fd05fe368c0488bb4802b2f2c0458bc5008601240528bcf002a2f3421a843b17922f1c1ed8dc90b1a3c72092c011009231bc09c411f85fa00440248141023e3b9a090c14100220124090812c8117022c5e481251796004402486e7177204dc5da81d9179a04ee2248e52826f054c09c4125801e00fc5de82ab1c222cac13486af024a148416b80d3887e034a092c00f007e2ef47088b2b04d214a41e887ef0eb61c8c069c0151799029e01a86dd1bae1c9c73686010ca2001c02b81230495022e01f8bbd1c222cac0078269055610cc35783cf0a5217a201fc2bf007d0156012838d047d00fe0208049007e2f246e48bc7011601545e2408b807e2f2402080491c81015601f8bc90082012402a8bcd08921a0202ac03f179201040078e1116560124058844b179e149415781510e4900fe020804901623dc4007845b059600fc3a18bc4807f14847088b2b07a6003c357804903ea2f3c22b8451179a2f1c711869d0c1613c465c85811771003e0078bbe803704bc5dc4019879e3782007ce1116560044024800f0a420c4400c8bbd02763db41278bbb0056094c5e2852507a22f3c029845108ae18045e38bcd0d2613e45e0849b1c4e3b8200cc00f0092149c2948bcf178a0af463c400f9c222cac00c8041177a09b43ab8e11165600640208bbd04da006c007803f176a3844595804905a61cba007c5d3008601045a0803f065614fc5e28e111656003c0aa401b8032006c05381dc803738445958041177a09b40218bc5007e034c5da801100922f0c54582b103ae0b5c809843302823be45e486631771) (q (ReplayFast.packedGroup 6 0x2c64a405585de0152008cd39043200442f98e150b3500461638e47007a016431e85d307b219241c68e6301e2350c194826f002103c610c803d058e0f643248e470a62190c01e8219058e391c1c68e631f3e18f41f2865101e205ca328c219007a391c16383d90c920e34731864f9b720d2411b464984322cb411f42c7843209641638d9f0c9118f669c8219007a18f411f81311f3d050e32783e51a723d2c6b3893d1b66397417e80b30ca218fc627865703ae324c38a814317ba371c32582031a020dac66e465787ca34e46dc8cf68c7f24f42e98219007a0c6c72c80f70c7d194669c8c248c9f086401e823f0a3a0e347cf80fb0c9e24f46d980a11f363d9a327c219007a08fc7cf80f901f6147432783e51a7219446a18cf68ca308640b985bd062618f2327c219007a03cc02a46499a72166a31ac62315fe18d47b9462386f200f410c8ca5058e2d447318623072e391a321c38d1f3e03ec7cd40f181e218fe4e9823e8c7b367c12c82c70b3518d672383d9165918ce2ee8a528c63028c04f84ec83af18c40e881cb03ae314a318c6310392074c6194631985a30a2316c5c509b6041c43440418082009412d82590906274a311c4511c2a3eec24182288c43114460b461f833202fe24180fc80030aac05f80010f71156e13683d30ab5186e2708a8c8c1f101477540a5814a017a303c03d1a0908c645c88d7046208cc4a545f786c23c5c2d045ef9cc61cc22f4c5b70ad1013e01480bd0292013a2d7c36905f1162651f84d71dfd160e2da85b90a791606040842c8afb0bbc722402f855a00bc6e585f68a87034402f45399122153c4264431817610c229bcd4502e109260be8107049114b62cf8f9e88631064218862c820714b468e81030202272a296c8351002041c409451381fa197a281c4db020e343a27ac89f13c22ab2279c86b03f626a2124c793049107e619c81f889d71fec0ff888289a303d47c3449f9a22344c6028bb308321ac221ec477093e10f2259c10f0049123e0988aca849b036412641558392055221ec4d1096510be0f1821087b7007c78d43578b6e0d5a0d8c4db036106be26b81ae85cf0f6c173427387a609ca046c1df011904de0ef8136884302d46004413804e330a15dc2bb12b50f1e0d284f28787010434043c1819e34ba1dfc5c317250ed62e185ae875f0bbc7be43878b8a25ca1bfc5bf1dbd0da62e18eb086b3136c761435789023eca198c57316ad0c8e05f8bde85db0bb445743118aba140a181c553124d0b9e2238dd285b3353c1e0842c85af032c04142d387aa39ca0dbc0cb036d04a60e88128858b0de4214839e84e700ac1398de0857f12fc6a642b98586159476b42b18172183a144c5b3166d076e0ed861e84df119c2c583bd10c109a6088865e84cb0e6400e426186c6376c1a0425f8db2308206ec05900f20372129ce6507d109461738302849f1984775424d88960042125c1071741092608384db035908f61cb801c822b048c08a41f986520cac162822283eb0d84672414798e230ec0a38b848027004c29e41dd89aa277a0cdc4330e1905560a4842082a30bbc1768f9e82971cfc1d0413f803e008c59883a0825f1ff40978103020e2042097c8310202271a096c4db0ef104961a68a56824315c42b68b00823f03b40ce41158202052c31a8f8c81a723fc2aa8a96814f1f241068c82813b17746ae4099870e104204bc56b0f1102562e285fa8127335c69d8fd281231624744408f80420452045c44f1ea101d63ff832880a7010472c404b991a320a024c4db020e3f7424640478aea01bc26e8d2680870bac00c403f967e1f1201cc3e10929006e153822b172d006677d86e504823d9200ac2850049004e2dc85b1064d00461648f54801f030c130400d9856069c5e8400b886a02ec20c84b1030618fc31e86a30c260fcc0048072800b0ff4757400380060bf41ab4003802a2ef40928bb51c222cac0068bb9028e000c00780b3002200145df82ad00162f0c5e2822107a232e400c86011c7a2eda002c013178600545de8005024a2ed47088b2b001a2ee40a3800f016600441108019176e38740158b4f1775004e00780db179200545de8005024a2ed47088b2b001a2ee40a380030132025405982b50c622f3c02786010026402200ccf5917d23cb200ac00d1772003c001809d0d0a2f240518264800b003c05180a1000a160c5de4005801a2ee40018e11165601240028bc3055a323c5df8bc9025e2bfa006c003001e035c5df82ad17860abc5e782ab177a02640928bb51c222cac0058bc5001a1804769849b0a262f32006c00f01ae2efc0058bc500060ab45e182ab177a3804753400b80060ab45e182af179e0aac5de8b0f1a45000e00780031cd2000c708800b001e00e406e400b8016000c04b8125176a003c05980a301423844595804901b6035c3198bc917722f3c21a800d028e2f345de8b911786160c809400b8006025c0928bb5001e02cc05180a11c222cac17e800b177a005406b8bb9028e160c6d7401580060bf40058bbd002a116c0078e1105b2037200ac125176a003c7088b2b17923d1c06d8bb90e0a2efa005c2fd01a62f1404b8125176a003c0598e111656002c5dd800d17923d1c06d8bb9177e051c13780751b7e3ce43338221002a26245e74015801e00345e480db177e3d1c5dc80d3178a) (ReplayFast.packedGroup 6 0x954409859b112a366c29d83290a1a143c3ff807514a236141ca870904d22dc43e081350d1909a61348802912b034c41a8339002614ce12a83bb0a66224623e870c90270ce4009825504ae034c2e9886b1026366c29d83290a1e04d609a80248027174c009488f8b1613b2441c7ef08b611a465f8aa890d7119c23680b090d3162c1de884d013214ea426c58b077a116206ec6e701621a3406e48358fde361438486bb0fda3dd4418c9190aaa2b42413c36d0fe1204e1ea80d28dab13b40f686d49023397403e8fac901735245a988388ff70d6c3fd47fd86ba0d223fdc35d01611b2636487ec8fe323c42aa8a748fdf172c3f6cae30aaa24823edc5110fb51f8e27284ed03d213223edc5b70a1e12cc24a463d83da18f23e2c041098501d617580750691034e06985590f891f5e0f380108f8b154c49645638ac627aa3e0c5610ddd1ee626c8ee28f67162c1de853e8203135c08043bf877e27523d7c1ef01611e4e3d98fe48cff133433f4101820236ec28c8c228f2317743454789855a36923bcc38b0965128e26d87f0823b174c23885b70b7601ec19783a7023a128a3b9c25500f502fe0c780be8ebb0444012475b89aa134c55247578bb22c0233ac4d309ae223a180c6750601122e2678475091637b21a0caa3024b0d0409289ff112a2b5452b474b881215a21a0c12513fe1d2c5198a5708fe20cc38481f303fe19e4413834102263c123a5c9ff024a17340c28a33152e2a2452b847f1066134c38481f31aba19e43458571068225bc541817b0e8701fc0e0473f89be05ec3e5473195fe22a2092c73113e61cc40928a24889b163c7e0844d1d5d1cc6519834d13fd1cbe668832e8e57153c549451b8a02146a08ac1f702291c9e23e84948e4b03f40124723814234fa0dac37503691c8627084f684a30d340ff8d9304a11c0679287010bf91c7e60488028637079c7a4403380660c6a2d3c0330b4d1c6e0198b5a8e3300cc48a405580660152020c033008100460198010896700cc25945ef806617ba247c033091d17de01985f68a5b00cc2964269806609a2126c033049905460198150811700cc045413f806604fa32fc0330cbd024601980908e2b00cc7254713806635ea386c0331f351c160198d768def00cc77646f580661dca378c03316d51b9e019897480bb00cc02e46d980662612369c0331cc51ac60198f168d5f00cc79a46a380662cc2350c03318911a7e0198ca48d3700cc7cf469780663e9234ac03317491a360198e308d0f00cc760468580663ada341c0331a9502c601980b0804b00cc012447d806611f2340c0331a3d199e2b986668cff138412f4667846a18b2331c4c709023ad22f0c107015115fe2aa854711f106162ed85d91a122a44550867f0bc206140198199050a0e4c01241858066176c54885d91542342433f86510bc211ec26484070812356c13f896f1506177414285650cce2dac0128895010e037c0378b11163e2c6458d8441056a15fc0e986f10c720612328c033050a010401982850cc60e446bb45e1951219fc2f08a8d003a2a8c62a8651112919fe2ec8aa11a122a5c2f085df04fe25bc4d9882f1545199e3e5847b0992101c25e4663868e3c1a32bc033032229542048f34866b0cd43724651820e26ca1cfc03300821e44012401580660e7c78381990029145601985148c9f1a1c27d46498bb634ca321c347033d18fe019807f0bfa0b6c16e8f250386245423289e907fa113c1fd863f080a28da31fc01f04f61a322a2c2550a8918f67ab81388c6b201c0d588508c4710e43ad46078bb61f022fec07f054d022604480508baf17f426d8d6e822f124c08b45a7850a01022a4c5490b4e2bec2ab8a9a8b4f15442a58a948a9323f449585491261144e2dc85b50b7615045708d9a86d30da417c85a70b5a31d2052c50b0432147a01ec4190df50036006805f014639c401e8219001a029402f80a11ece144c298823f0bae174c3038e9b05d608da303c03d04320034052805f01423d9c2898531047e175c03085d30636150c1c88e63004a181c7cd80fb0c9e129c0b945d78726175a2f6cd0d079a344a18dc31b00aa1212289c00d00be02847b382190c9202921c2c06500d22f6a163c4bb089e0e120ecc5691895075e6428bf9034e31920a1c5cb19b503c65748b09156a2bd202ac5bd0083120c2408024802316dc289400d843200f4008893d1b6602847b385d300aa396431e80f1002224f46d980a11ece174c01e821900aa0f6472c80df06fa39747a581430c7e075c723851d165a190c02086231abe30c46158c4117a2311400681c90015075e0088db301423d9c31f814301e224f42e9803d043201541ec8e590146027c72e8f4b07ca18d40eb86490bda08a20ebcdb901be192411480fb03ae302c6178bd5189a002c62840f1802236cc0508f6704320b1c0088db301423d9c1ec803d043224f402a85d30ca2050c08e8e5901be0bf47a5853b0b7a188c07d84830cae0ca46af80f1023a072c61c81d918b103c66d98d5f1a720f9472e85211b66027c1ec85851c9e35ac1488b4501e233b232bc011127a36cc050803d043201547b385d307b2396429d85bd01f624f46d980a11ece36e410c85851f9d194649e8db301423d9c2e98219007a396431ec997058f141411f40f1965e03c46018bad180903c67598c571922))) (q (q (ReplayFast.packedGroup 6 0x3f5406487fb08da0b742cd40c98a3e16dc29680c9033e03f2064cb3f0a5a00841e4859f02ca05840648a3683cf033414540a580660044401852d0262167c1cb889703e2054413480a5181e147c2d9822b0f9209fc0f380ff01fa13ac30f81930c860c923e4c22b181e00442cf88970f92204e07f8d850e121aec2468c2313991fbe13c825a8f93271427587230f91079e6c287090d7612343f78c2313d615b44da419f83ce067c6c884c2900700440198397112e07c40a88803181e0a041158f3f077d0a066c287090d76004428f8b3f0dee04c4405897105023572405c3a9091a35bc07f861f139e27844554803802200cc1cb889703e23cfc607872a8ff32b242a7890e8fdf0e1c4e647db8bba29123ebc2f7136e15d44a047c9938a256c192472b94a21bae4a28d5c88d73bdc244426988d604c437b41f183e2004401982558ba6406c3c985050732054419c89d319fe12a412a805300aa265c07b84e50e8a09a20f8c0330022141429e85d320361e4c13781f10e561b9c3e0852d0dd51f0608689ae8a7b174c2c682570a791e4e1ec800d1fad1cae0088033072e05442e985050dd6167c02a83990126406c11586c88dd7004436ace0920350efe44b894509ea27345f783be83e300cc0088399203608ac13785050ba60e5c0a883d707c23f5c596825504ae161434d8055047604c427289d3132e03ec36480dd0dce07c418589c48d931aa427a89cd10e6175c4ea44f589ea0e1c2b68ad713c222fa1acca69111a0d644d6465f83f622222bfc1fb1ae114ce37584048a5f2acc6cb44eb84b60034391816e88d716e42354485973a306c0a48c8288d716c4052432b867204be106811b1836320c097854f0ff1029e0ba854302e5029619580a5065100ce01980a6860f11ac23280b0814f3fdc7c540a5814a3f6a019c0110ba614142758011003a406c24280330956174c1ce8f0b06ee3f5c4e98307014d00ce28285d3006613ae1c98d7d04aa2242019c5050ba627641ce8f0b094e0ddc7eb800d13a63514019830702e91216008901b0a0a174c00e839b0722129c6be86d304aa003402a802509ca265c4e9848501f614bc106880b192a309c63487f9034a1564275452f8ba600441cd84a7203614141c88d7d001a09540128997003a26bc2978531814602b4107452f8022406c1c885d30a0a35f412a80250da60e6c253800d13a603ec4cb8055090a05d418583491ab608dc596449181fe1242287c4d309aa2a9a256c4a50ef23c4a248c7932045123e3188580889b0e2c36c43dd8ae2128218ec04109950c5e2b68d5c8023004412643058a8e15542b88906849b04d412643038a8e155408e81a1120d0bb648d854f15bd0936496854f15f907be55c854f120904d62a38555126504762a3891c82030c0c2bf83030e5623da03ac16f02e6129402f40598ad6232a021c809125a216c08088d6802711ec2de4011906a034c0098043002207bc44781ef00ea0472008c04301a620d400984a5026a004412a8531063a0c2c12681e1071612cc0b940118022034c41a8013008604d42c6858b094a0bb41f4807b1682197c02c8131021e1f5c05842ed81a620d40098043026a12941dd852f049a07841ec8a1709661244176424d81a6004c41a8043026a162c2c2858d094a174c058836500b20bac30785bd072a124423e824d049f05c41868178849b26e41a585bf03e609ec2b087f1156e3892008c0d3106a004c02181350b1a162c252846d049a3a4c008830b1a7205da008c04301a620d400981350b1a21ac0f3858b08da3a4c127807b1682197c0878010849f034c41a8013008604d42c5846d0ff6163474984a50b0a093c435824d08d21fbc2e983a70a5e0f7450b817701fe0c142de84710f821b2209ac4a50ba61f6c2a28134823b129408e886b0b36174c3d9853d0d2a3a042db85110a1e123c2598170823b174c12b87db0a7901d625285d300e9010e06988350026010c08e8133062e27ec1c582550a62224208ec0d3106a004c02185930b16163425280b100b20fa41dd8b7d062e123c3f787ed18423ccc08e431787762df43698d148087034c41a8013094a174c03a8042826b14ec1dd889080eb14cc3ed853a8087174c29e8583065e04c432f4013906a004c2e98043026a0954298831700e904d609a883500261634021834b0fde0ce403d8b430a22143c0f5836500ba113209ac5d301a6004c2c5858d00860ce41dd8b7d0a5e04d47bb8e930da60caa226cd850e221fc43e48e20826b0bac67f407588fa16f2021c5d30026010c12a833900ea08da02dcc6715dd010e06983390ba60c9c5a083bb0da5004e19c80d3106a174c009805b0b3604d40f7844d0a7616dc26f81ef1bfa13943f68043072a1f245b8825e889b0ef427641358672004c2e988951b3614ec19485b70ffe07b43c284e480b7174c23384bd0daa13b412a81ed095a0ca429d82ef07760092009c0d3067220d42e98013015e02b423383bd089a21346cd840506ca0ca43ff87cb072a21a2009c7ef00260d2c02d859b05963614388868f104d016e00980d3106a0ce409a831d04ae21ac0f081e707c2016a3e0cb811ebe308c7c889951aba1464525405b8f96016c0258269907233ea09ac5d30f3614f429f85830a220cac3ff81eb07aa166c6fe868d1ad1004e06988350fde0ce42e985bf0026) (ReplayFast.packedGroup 6 0x33f4293883a83eb001c28d81f485db0b344fa411d823a0c0c0d081ee823b0474176405989a6298a019c09900660ca41cc8473128a32fc1138a5100b2001c7904539800e287c2a788e688e70ca41cb809886530164126424b8a8e1554476403380b2026412680a509ae0e5c0194205833235a20f8c1991d9d00ce0528945000e1b1c79080331b0e07c202cc059044e026410283990496158452885a516c6155426a890c849708141ca8098840b0ca404c8397197e092a0c5c86b0316198c102437f89aa134c500433f89a629a2194c24b09a620c2134c0070a71092e1258059044e001c194901b0456050c6c2870904d20efa194ca510ac2169218bc59b1b3e14fa125c059044e02641cb851b065216fc18b837f04960cfc2d1847288ff135426b884e888714fc1ea859a865317345288d5d08fe1c24194868b0ad626620edc44303b5146e00388210aaa1fc4279834d11cd13ce4758555149511ce287831706fe15bc6ae424b800e23642aa89f080b31b5402c824b08e6155426b886288e7135c422424b8132092c2aa889b072a2282125c24b08e6135c4294473813211cc279851b108e137446944f39212137442b4473872a212a125c00709ae212202cc24b0ac6158423980590aaa218c04c83951c1e25f202cc059119111ce04c856f0ae622cc1ca8e0f159d092e125837f0b9a143c6ae437f800e255c2aa88c48497001c199847304860dfc339824b0b9a35742ec8b2313d608d45ae424b8132001c125831688e702642df850f0dde1bfc3448d79072a11cc2a6855514f626a42798dfa8a9b235c14682e31aa2214c083891088e70c5c2a684728b4b001c6ae85cd0b4a239a2d7c2e3020e16ba125c5a5049621244688dbb100915362ec80070a9a155449d899f0c5a21e22a6c8d10bf22382125c5d90b7e1bfc35e86df0486001c1258473094a021c2d2854d10911696003855512760e1c4cf454d91a2238446e823500de2f9a125c007049619345cb88788497001c125855513c2267a125c24b11a114e647385551439143e2ec8db10ead11ce00388df14110c5e0038a1b0aaa2392069c18d0de2070c0df80fd00f23f0c34b409988e63bf423985f3062e169423980d3073614e404c854d0ada1374287454d88e623ec2a78a988a1f143c0c28a20862f11cc2f985a508e604041cd854d0ab2001c49788e310aa241c26b85d90b9a0c5a019c5bf1b0a00cc38445a58c3e16922f9c01d020116962f984730b49190e26d810712ed17ce2f9861f803a034a2f9c4731dfa11cc4898473000e15642a688e30b9a3614384866b17fa21522d2cefd122619d470785388a1f001c46d854f13f913ae115846a89133da45cd83d119d50eae1d58eca88e7034c80d822b000e11cc2ac8f8e88e7001c235c8e713a2235a1dfc9cd13a228321d5c5a5091109a633586bb04d212221b2c4d30286361438486bb1ade285423589d108e62752195c041032a1322194ca7505eb360452542d580fa10b2158c0f706510a2e37381c4850314147eb83771af903c61c980f0817f04c408680be83e31764582419f8bb224da078c505112102e62538174814b216c2a788ba813323cc2a78a7e806717643778d8d1589004660281ab1929001e0198011073203c404c80a5034607c400882fd033e12a419c8f3f0522167c13f87ef1e9e382c6598cd317ee09ac15580b905620b540038e970cc9067e0f880f1013208ac05281a3002200cc1cb84a90672067c113852d0b3e008406f83db031a1bc429984e518c60b041ae8cf319f6382c0ea886b17ee002c67b419f981e3614384866b09520ce459480c90dd614b401083db09ca33ec5078f5f05ea20e2078c03300220e6404c80a503e20044019839701e2067c0fcc27f1e7d067e0cf852d1e9e382c13c81bd10d6166c2c380dc833f303c0648d850e121aec335822b141e12246b785a51aba1fe424485ad0fad03c604c822b014a07c40088033072e05440cf852d00420f6c098810d01e2063470581c281e3303c6c287090d7619ac4dc80c9141e35741d580fd02f603c42b68a3c833f303c06482270e55032628784d309aa153c4804099814a07c40088033072e054428f8b3f07320e342db85b1033e0f6c04c84e5019207e419c84a901d603cc60d8c6319f633cc41c8f5f0962041456640c9802200cc0f880a50732303c59f838d072e067c1ed86a90a3e142c2d885b702a204c408680fd030e063414080c9015e096c1b2832e81930a2c2cd868d01910a2e70a8e4f065d0a066c2870f0db6116c1f083e30e661f02052c03300220e6405281f109520caa0cfcbfb0d350296019801107320292064cc370be60cba052c01100660e5c44b81f102a20294233819f0456303c6c287090d760a0429681310516202c13f80c88517303c6c287090cd608ac145428185be166c2c383be833f029405680a3015e00440198397112e07c40a8851f17f6020c2d886f704b604c4197834b06ca303c1408d850e121c4415386bb0d1e0b2c405836d14d102960088033072e225c0f88151100614b409880a50456067c275861f04fe1b22275c011014a08ac0f88033072e303c6c287090cd6225c145ca0f1b0a1c2435d866b08d609a66b785ad05ee27520cfcc0f1025032627a89cc814b00440198151072e07c4401852d014a04c4010851f167e16c42068f73065e)) (q (ReplayFast.packedGroup 6 0x1394207442f8f0a1312207c3db19f50f7e2ee8a4a87b72bdc2708aea879f39bc3f543bf8c6a2d1a1ddc5850e62335a1c5c38b17090eae1d585270a5233c21d5ccad0a4a32da1c5ccad079e32c217fcce7188a0bfc65a43858c362a421b2c029004e000a1acc83703ee22b218bc47b062e0de426440dd90d60372194c52d00390c6e26a8a34863309ec259431788f638a43e543059a9a1012181c39909510b6e34f89e8856715d426c83aa8557133444c42738b8a3632080c1010a91066e05e819a84e30e4435142698a221512133c0d9085d097601083da84b3019c1c2422986321342112c5d91dc9085e01a8da283eb176c3d641ef806a2b6a04bc5d9012d030e0618e748017075400541d98bba3e720dac5731cbd062e26b8a64830f37c438f411d899a362a064c4d309aa240204cc2a51e5101de270843c8087134c26b88a28067172c2e68a108003000404c8395000202641cc850f0066032408e4033800202641cc8e990002010c01981ef000e0ccc04c83990a4201dc28d836103b2001c01981ef01320004021807706c20ccc1cc851b193e338c2908ce9031614fc65582671f9636d430083d904e62e5203bc27b00ed010e01981ef000e0ccc000809907321484021851b06c2061c0da81d98b2a338c1488ccd15fe32ec0638cab042a0aac0ec41b599c60f2c2cd831719d20b6c16e8df71b3e0ef421b80b117e232ac0e380bb0c2e0f645ca4187830e001c01981ef00860d8400080990732146c1998c9f19c614842ca8291199a2bfc65d80c704e232ac10a81b4830f001c0218361000202641cc851b0666327c1ca8007006607bc02183610666000404c83990a36338c67484370b360b7429085390316020c3468cab17e2071c1598267042e019405d8da6808700cc0c3829f0066001c000818705ba0ccc04c83990316050c13d847d014a36cc4368042830f000404c83991d32001c01981ef0b362bfc000809907320a9c13d8395000e0ccc3f28083030e11f435c80cb00420bcc1c180a50e2620443b88d5f0c5e20e460c41ef800e164c1ac41d984d635820dac2ab1ac1061e1c58024814b12943bc849480ef0e2c02e400180020264052803308d20e241cb89e900fe10540038187000e0d8428d81a305220f2c1998ce317e202ec03b86150d6e118c2198cdf07ae07d20c3c6b1080a0afc19440c9860a07bc2b689290a9e2be2000c03303b2029404c852d0042001c00080af015a0d9c2cf86f1114900060038033014a00040da81d9013214b4112802107b610442cf825d01be0ccc0d1836104520b6c3468595038e061c18180c9045637dc0e081e304b220ec2a7846a84b3338c6708ce718be002c5f840c98066001c0da86c71b0a1c2435d80c906c2029404c81d90a5a167c12e83330a3e0f941eb85b70b7221b47e8893301fe332c2468dcc845318742cd42258042063417986af0e7216442d0859b03c20a840e041d9849a06d60198099036a14b4137901b0042103414f901b013200cc296859f04de001c05281d900421bc435c8364836b08942ca81b4844b06d42c6858b0066029404c8229044a09a43f88d8109e508a605880791879089600381890286361438486bb044a0d2428983bb0d61089618d80ff10622e243f641b58066001c0008333014a02642cd82db036a0ef43d98317044a09620dac0330b36148404c80070d1a071c0c5853f1cf606d428d836103ea338c6708cab19d20f7c1598b950182156a0dac189054211cc34a81c08317001c57f40018b2600cc000859f000e0264296802108ce1034199818b04ba08a414f83cb1a7213a41f0886d19da33cc67e8cb3036a328a114c0330002167c0038099014a14b40108467081a0ccc0c5825d08da08a41158365000e0ccc04c830307ce1cf42354365804215840c685f703c20a8c0e042298066167c003825d0132327427483e1126633b42928cfc8317167c1e580070a420f5469c83e10a261a040c5859704521cf46768cf3173a334c3118cb28317001c090caff0a7d00061268599013202941b2858d0002062c26f888280033a64003833300662bfc64e809906ca148414883cb0242146c1b081f5199a32ac1f3800117290486207809908da119c2c680b1000e0ccc052818911063d7c0908ca118b612c44924365800e0d6657f8c350a7d048635489b9000e050c0908ea8825f206467240a5800e00cc04c80a508da0b7405180a10b3616441b28834823f0fa41dd83a2814b026405283970ac502960038099077e0ccc27a8563010614e40978007006602643638d850e221a3c2988333059602bc0568367023e08ac0528edd06b1047e29680210b3e28dc38986af0ee2047c4e244f5813200cc2b1852d0106001c1df80af0a72119c2cd82a708ae08ac4528eb9000e1b1c6c2870f0db6225c052835909ea3d7c3a6456381320efc003824d0a732bfc3d94197832e0c72090c1210a322afa221c1970886131c2dd82408887065c264412f895204ba1dfc007028600cc04c88350a5a0efc29c8d850e221a3c2b0834b014a363c221456180421abc13b8193016114e600381431b0a1c4434780a50a72110c0fd836f106620ec2a788ea8887135c4d68e0f14d10efe41a800706cb406c1158365077d076628288a50b1a0764221454d880a131a239caff0b060d22194c2410b410c0e1b08cb319ca) (ReplayFast.packedGroup 6 0x3eec08885b304320f540e3421984321a7c27a83c2843f198459f84451f7604442838f1906b2374c237847b0f960354092821f04321a7c35080ed01e62d4418985ea843f087c3308b3f088a3eec78c847b02221f2c1bc846f01b6035406784871ba60d64683869f0d421c1406f80ed09563d340a0829109430b1c1dfc807077e2d1c428802d1d062562163c0071271087e3308379088a141c59f8fbb1e3211ec08887cb024a356c0e3cb8f0ba904962de821f01f21a7a088c1111d39048605e8056822311147dd84bf058e078c0f68ab307c60f841cc8599038e02ac59f822b06f2341c357869f1e9a0a8c0e0889702220ccc19c8a1701fe001c4e4411182ee046c6698775173a14d413a84dd1f69024e01d80690872375a009c5170002001c2a9850d0b0a04443cd853b0442004c05280928027004c0908341068a195a090c3d7089904460008585000e15542d985b50b8e048407f8111014a049400c851504fa29dc6c287090b7e186c25086631f2504960008007014a177a090c5170002001c66b855306f2048402e8125072a177a090c5b3092a161466b84071d7e048228cc0930ba6177a21fc6290d26126c21f8b330e5912164b6834886b3028474541f790ba37f2047c4ab041a023c641848508d5023e25581f7011e0f1467641f78956083464181f706b207fc2c6865e870f16cc1c344dd98862e7417e8745183618240708f6e895b167c01244a38bb61c82158c2b10b791236183842c88ff141c80243dd8b820f72212c4d710b110064c0810710c90f7e1f586488713134c56c43878b6e16ec67f42ed8ff6158215bc563160d0aae26a8ac68533135c155428d89a6260a0c2c4d303090a1e0c0822684971ca409ac27d08f9029600080a504fe010c05285170496166409a424b8666029402180010a2e04d413e89e907fa1a3457f82dd00fe0b6c11f81bd0c7e36cc2b3899710da171c2fc8d84826b3a642fe40a58002145c052846907760402052c0010086092c09a85850e7210042cd865306ce0292125c001008604d428685850b36401432982b71c0a35fc14381c083eb0e3c0524185899a29820c0cf090b6e100c8028cd9088606020a1ce9d08590456011823e814b0a14378404380860cec00080a504961614286827f200a0614234859b02860b2c1768115070e047414681f509590a36146893f046a19bc32e8298870f21cc4ee85a113a904564d0811508e60e1c1c489550b42254a1c4c5c10ae608d469443878b5e15cc42f42ed8002092c2c2804304fe02942869005110a0bb44d68387091a0a321c3c1f512d10bb6239894f0ae60bb20c2c001014a14348028553030a27fc4d9896f023a0a32125c0430aaa151c00080a504960e1c47189e703ea2bc21c3c469080609fc1c485810d72188a125c5470aa62a72021c38707be154c28b81250002029423480430b0a14342cd90050596092c33b81f51491092e0fa8a72808702942a98517024a10941c383df0496151c2e08395008611fc2ee8d190cf619f46bc85e50a3237aa23fc9e1148110961ef85530a2e049400080a50a8e11a445d85850b360b2c446867711010f7e05285470aa6145c092887d000211a41ef8403084a287c2c2859b02860b2c75e442593de27dc0be8ab513e90f7e2aa85470002335c4714387814a268400085530a2e04942a38469135a279c2c2859b059619dc4d142d584fe00020c5c30705a9045626b84cd10ed0296019822b014a04544e88a06822b2704052c0a5006608ac2b884d5070d02962aa88d6806717cc0528abf000e02942f984dd022a00cc2ed8aee806700cc0d0411588fe13742f980a5022a000401981a1084a128c56880a50be6226c01983df04fe07ec4c9825f17c61cfc0c544258be6029445b41158be60294000889b0066221c53589a913f2068408a8c2113c2176c2ee881d0b3a1c245318a6f145603fc353847b04fe12544b584a50b521092019c0070065137605285f315c511fe05285f313c900ce26e80010be611fc2f980a5006619946c287110d1e20846c7466590f2360443f44dd8be6029453a447f84fe144a052c00701490936286870c814b155448680010aa6216c2f988d708fe239c2e682e309ba246412688ff0bbe19943be847b119e202413e80a48ccb0a4414680870cd912b64c6898710ce258433284a3050a12b44c145af859a21d226ec4dd0ae216ba336c23510810aae26a82aa856b0e3c39241db856a076a332c95d10ce252c5f0880e8cc70b8c17288d88c9b09042764635880e1012317c69f0f8918b64cb81188c470a1438244a18942234a30fc38d0de1034e35886d908fa009424980d280bb0a1402e461b8bba23aa30bc4571e05108e26e842289fb137427e46158e5e0d222fcc7090cf226722fbc5710ae625422f9cb3f0001177e2c28cd715fe34ec29f42998bbe0a622d2ca5d14f20fbc53845a3957a1d1a2d0c1fb0cfd16460b5816d077d16361d688248ac719b4551455b8b660b0410e45498b82354a2a2c5dd0bb2293a29cc37d1679144e53b8512843b275c10e84c48a2b14543a580248a3707fc0fb4513957e15d44c941f7903e07dc445450f953e2a041f78a8e88d711ac40044f5832a1312279ce9d091d13a602084c489b306442408409099113467f78bb0891b176c53944738bb62862235c1fb103d10f67a08568881f)))) (q (q (q (ReplayFast.packedGroup 6 0xac69b8c3502e632b41318b14806f00f401b4017802e00ac60a803d0c221d6420a83e3006f0b4c71d8b4a802f072c0158c1501c200dc0d5802d00d2002c01e8b25164e1f1c3158dc71aae370c312864b0eb2042c0848415090e0f8c1ce8e3b06e632d405b801680e7111401e809a80af1d645f5404583a2002c31486370dba36dc7a182a906a60bf419d835f195500fe21080b51d2100ae01580d707c232ca015ccb301ae00ac1eb8cac8057036c0af8c71029e30ec0e58163170a00d465880c501ae0f2c0228059164a10cc0cd849b093232d40758c5d00ce0024308863b1bae003c654802b17d6009c0d38073083e32047a28648801f00f400782ad196e1a0c655402b81b6058c5c2803502be31c40a78c3b039632c406280d70336126c65a80eb18ba019c21983cb0012375c15480e9093212741d3804500162c945938057024218043498629065a026464c802b022e32bc2148379188e12ec01f8fac822f01641ba8c0703de148c17483b50be21eac48b4099854a02641cb87de80af37dc4364009874e2e140058dd50c0a1084028805717d6002439e886d0dfa0eac15e8df681d72e1406b83cb00162e640f48caf01d61814210805717d61cf443681b91be903ae01e86b301260aa40588457196e385c1578415083232a47ad8bea81b70114254406382c6018a06bc0451d9102ce414882d0a8e20aa038cd31084101162498cb2801732cc0228c71028208340058cb101662e1403880c987a2023661a8cac80e302340d1804518e2002c65880710192035c16c82e681af32dc0388beb01662e1405a803500ca002c658804518e2050429f83ab11f21cf46f98cab03b6099c65a40c980e22fac0598b85004e02d40058cb1008a31c42cb844b1952374c06d84151d21023600583e1196101c60228c7100e206ec60a80c9170a051461d8cb30016023465840c9801632c40a08fc707ce32ca038c04518e2050401e820b1caa2e140228c710282077c61d81451d423052005c04518e20504106800b008a31c40a0803d037630540388b85028a2c2c61d40719caa002e06480ad19663afc5f5804518e203240f18cb5001630ec0f08cab00e200dc05d80650b2a32dc1d581da819301c4022835518e1002e0a0800b095632ca005c3cb00160114638814d182a2fac0a087ff18ba06a403881df019200b409e803d000e03ac65780d7075614fc58340eb88320352005c04518e2053460a8beb02821ffc62e81a903be04e406f800b07ae32ca005ce7f1a9e32d40058cae81af0af42288e4880e3035c0d18beb007a05046d98b85004e32a405d873d07a637843018dc30caa01c464c82911c11035e0a08045041a31c206ac0bb166a01ca068c0d51875032621b8435196e1bd465a4045808a2e14059c141007a36ca022c04503e632cc0a48c15028e03ac0a08116813f13c4658404f839a072c6558229187500f6318803d195a028c75f8cb2807b013c6588cb509e231c406b803d195e027c0e7859a813f00f4657809f0142028c0278cb109e231c43438beb01a22e1406b8ca9086a02cc148829319320ae476b8cb70aba0abc2fa8e670d6902ce04f80a10146013c65884f118e21a1c5f580d1170a10d406480b3166a1bea01ec04f196213c463880d71952027c05080a30d0e2fac0688b85086a03241ba8419042e00f4308860d1baa1a4427c84e107e5085e0278cb10832032405980a105220a4c64c8ed70aba0fd20e7c41506b1036e13a841281ab1ffc62e40c9996603240518ebe8193013c65883cd1959013e0278593196d013e61a8cad0882036c65482af01aa2e1401a80cf17d6009c03280d918e202cc04f80c917a6181413a8217009e05040a38dd11829032606c8c71039e18c465a405985e2032419f80590cee0b3c7ff40c99bfe01641488301044e00040644301997e37fc27a8f27197e100c66b83010a963ffa178c2f109b90c062698ad285e3001c1c4428d8f62070a02cc28d00b20e220c2cded0cd2376c17285fd05960d0c3e1817b03e61d0a064c4d3148501666ff8007000203240c28ffb047a01fc201818100b210b42a9846906810326000800705e20dfc285875b0be609fc25b822b063622d43c080c9069a19a413583008a170bc42aa80c885e3001c6ff823d014a0bc227ac23d05e113762698a0c8637134c18d441d8f7a3b6c334441b82d608321b4c5c50bba179433e8e7c85a3170c1b4422d8b8a3de2101c87b020e282a05bc6130836107421d8069016e2564101822d05a234a2260c4490f5d12fe25f83d1079a2dca25fcc8b07a62dba208c4af09c9100620089488817233420589e315da2522181c3030955102e49589e313210f562e980f105d63a6a0e3c9b31bd628ca088c11106f2071c208840b167e02bc05184511fbe166a0e3c111038e166c1acc3790c4109b611c802484330d9402841c784da071c5cc837906b23ae410c43c383f623021accf4f04db147c1bc8b3f081a142c0e384c117322cfc0518abb0e0a020c51b82de838f09b40e3851e84db141c3d3421f972a09b465541c786f21abc7a741118cc211147dd8111043e071c1ac83c30d3e16cc2628b3f032a21ac13c8e0887870c4c3304359967e141c0a8821b00a9071e33081c7167e04442228fbb0a0e0c4c020812509890c4e10d8b3e8433086c01241c7843e11b43308b3f088a) (ReplayFast.packedGroup 6 0xe3c01d847b07360e5400a86b1050e183c028824109e5013601d8287009a100c027844305060c1c247404d80e201cc01183a108d20134288805100760a1c040404d80e201cc01183a100fa0132040c42d03ce160203ec3a700a211a401d8287085a160406680a30b36187411085410c623ba2039c03b00e61a7c317844300760a1c2794073803e07c2038c03b0ca20e5c1c886b100e204fc102827080e300ec7044057960e247c1d688fc80a3015c202404d80760a1c0268de31a7210b420180510809013601d804d00a30a1c318808100a2015e20183fb07fe0afc25e86ae80a3110c0a1404d8076013c371804c809f100c14287c4802f005c477404d809a00ec143824300a2013c2348041050a1014216824716f6067c46780011256216446a8667122d013e1ab8d9d009d01467808d24809f090c2538ca719da102c0038332809b3ae401d8e0904e10116118892d132608bc4f2403f863e088a01ec3c314f900ee01f803b007a110c03e827705421c6c183859a807f00fc1ff827b004900fe01e83ff07f6007c25e8704807b09fc2028b67098e130c2408c770e2500ee221842d04ee0c1a01bc365064500d60bd834b1f9900b61228008805701fc1464017926a17641138d9910b1003e0008333160e1efc665400b998e14a46854009996600241eb800e801332cc00783771ab6114c65a8c35196235cc6ce803f170a00246388073195e002c00b81530ffe395c1c38c5d099612c41e98822802f003c61a8cb1196e003c2298cb5007e2e140608521006a01cc6578069002e076c6554017815a3bc46c18c7a801f0024638809b195a0024638803d1876003c00b849b196a32cc0b48209034639740048c7117d602d40164029868e3fc200bc073195e32b461d801709f20f2c061800e802f00ac60a800b0d32355c09581291a5a0bf462e8de91955003e61d8cad00e632bc0158c1500162e14014800f006e005c27c4037970a0f44656400f970a003c61d8cad001231c424d8cb503c600dc74e838a806f00ac60a802900e632bc6568439001600dc65880c11c32014201bc009027631c200bc6990d3a355c305808916e9003e61d800f19621054656800918e200ec5f58017196601cc657800b07c200dc1e88070807730ec0078cb1082a002463883c119660f846e9844b0a7e0074080400f882a01cc657800918e200f420c8beb05ae02140db81a318ba003c0608017970a3504659400f83a200ac60a80e1195a00246388073195e003c3158dc70c72024c0c182a9096232d40f1868708ae32dc15782a11951003e22d802b182a03840398caf195a10e401d800918e201a4005872d196a32cc0f18d41170a0e2c0148051008a1802004c009013e003c69c80c91709003e659800f18ba005c0f2804d17562e12026c073195e002421d802b182a002c01e8035005202f402886010d261a4402682a90162112c2238cb7195a0dd427c8c0709c215e41fb4017801200ac60a800b1876005c5c28029017a0144300843f0119005e65983e103e601cc657801717d610ac04c8a8c801f32cc0048073195e00ac60a800b01c612c40aa83c7170a18ec69b8dc702ae30ec396808c801332cc65a8b590012003c02780bb07163ea45f5404f996a1124004803d08de003c0398caf16b232b42158beb009e39e40ab8016809f0f445c2400f996a00240158c15001600f40628b85005202f402886031b86003c224846f082a10ac02b400f801600ac60a8cb5018a2e1401480bd00a2182c35b86010c0a2d646568cb101762fac0278c3b0396003a027ccb501762fac6588009151a2d646568073195e10e41ba800b005630540628b85005202f402886010d260ec42e7860b0d6e181401d8069007a2c94593800f0392013c0e68c5d195603cc7978683064232dc1be852b004a08542f380e501ce390c23c400f80e632bc21c803b00d21b740078ca9016e118a062c009018700f402f40bb805630540d5802c80130f2c0398caf16b232b41ba8439007601a40158c15001600f41f083e519622e14062802900a20024300863b0d2618a41d883ab0d0632ac0e680c30e3607a40f68c5d1876038c0d28e5b17b219dc09340b7882a3d6a05ac169167101ce659802b182a002c05b8beb01ae32b40398cb1005a02ec0d581a918e231746a08b850716086430080d1187610fc05a40d181e604da039c073196502de1bc8cb300563054005803d0852020c0d1803f170a00a406d83cb07c232c406080510c06189405b83a3090e129408580e101c6034205bc03d085202142cf869f016e32cc06d83cb07c232c401f80d7195a2e1406080090de610cc01e84290106113c2288787196e0eac635855d0af502de01e8429010a167c34f808306f23ef42068787031e02da06dc03d0852020c1bc839d04ca0b1201fc03d007e32ca05bc02b007a06fc13c808a816b13bc65a402d996600b401e803f87ca017a016ccb100563054016800b170a02dc210803f0c02105420c8637195e035c65680db196a2e646238c5d095e0f1c05a8c7081b7002c278843f18e2026c61d40d787ae353a05bccb107a62e12039c42700e502d60158c150352038c3008637030600f40ea81d3196a32ac22786968137026c0a98cb28137077c01e8210802f00ac60a81ab005a002c61d80e1002e189c085848719660f9c25340999876)) (q (ReplayFast.packedGroup 6 0xac2ff870081af2bdc02dc0d700b6000411e89250a9e146457840d7800e035c54888b100862bbc1cc8acd0bae2b7206bc9250ab22bda061c89d15622aac2f08a3a805b284c016891e817f28b41cc8946814b0ce404ec11b041a034406b406987b633045834067870a139468880010a1d01963fb800700ca1c2403340658fee001c03280678fee045c6c240658f16019433c87a880cb019c06187f70d4e19640348065013a17cc05283310eca15c47c040a58d4e01a4032876b1f061f3204ec66b0cb208ac45a80e70f2a048c3b04067817e0e3c05f87f700ce0b8c1cd80070fee02943cc4067817e0484033828508f9019e05f866b05f203fc1cd80e5018619040908495050a0094080842900ce027415a815906710276090828501d60092033c7b700ce01a46308faf068e0634123809c820304841428025050619ac17c80ff092a019c034806502022fd45eb83fd1d7e064c07980b117e62f443188bf909361f72080c121050a009433582f901fe12540728101056a09640ac856707660cda080c121050a009432080eb831a039c3db87f7014a3b443a040e7800e1fda072c38f0d61030e13f8120817f19e409080bf01ca049c05f80e501d619e409080c30cf204843fb827f01ce0402075c0e50cf203ac09080c38eee2d9406140eb847a048413f80eb0f15039609480e5045604ac084806900ce1b34763822b0cf219643db8065052e0b3c3a4874f0ea62d9400a8102825719643db80650ece0a5c1678750825319643db80650fd204a43b3829d0ea104a63f486590f6e01940848331053a1d22084c7650ebe01a403386cd1d8e1da433c8641024201945b281b10ec6060439b40e5967e048205fc7110d1e1fdc0848129017e03942f987e881cb01a403386cd1d8e19e433586590c821edc032822b02461da43af88b516ca06c417d87610ec6124439b40bf8cf2039411580be81cb04843fb85f301c902fe33c866b024202fc09588b516ca09fc3c7412b8cf204843db876d1a3209fc3b740bf8f161fdc09480670cf219ac320812100ca2d943dc81b105ee0b8405f80e584fe040205fc121047209fc40d80e50e7602fc34d801c825319e432c81210fee1f442f9822b02461d9c093c77b16ca09fc3cf412380ca3702084c6a702121f62090c0010fed045e3fb85cd0b961e5a084c06900ca15c478840eb8cf21904033806516ca03aa080c78316ca1e8a072c6cd0cf2019c03480e502122d9408041098d9a19e43cf8b6501c9040e3b186cd0cd61964033806900ca08ac14d82f70bc615bc2ba85ad0f4a1e7425c8fc508061e82080cec70f410396033806901c903ae0d8873a81cb1dec763877e818709fc3ce40b384ba0ca204ecce118fe0dac66740138a2e0004009809d04fe154c1a0409d81ca004c2a9896e8027004c0598059013a02940728f150e12030c4b1810112c9030e05280c30f6a2962061c0010ae20404061827f144d030e11689a68167004c0528a5f00263c5438386c500860274009800101ca02cc07482d5129e25a455a867f131e05ec0f98d89101902ce2b8809d002606842ee8a2e813b004c78780a5000203944b38a5b0ae2135413f809d1451004e00080e5002602cc061827f12a5030e05980a500860004075801301d23bd406180430002029412581031406205c0ff867e820715c423982cc81870294072895112aa17dc2ed81a081670004009827f0166308438386c50e1219ac021800101d6004c07480a501ca030c0bd8ab51319030e0748285150a030c07f898f1f1a250a059c0b301ca261a059c2d50027004c5238013142a177405985710b7e13542f2867d1a31004e0598571002617740d04013816603ac000804301ca1354610870f0e221b6c34780130f1e1e344a6824b102a07fc777825f08ba11842aa8d9506e2138c3c44013816613542b8804301d6000407285470206010c009895e8207092c19b881b030e048c59082cc8167151c07580a50002010c072851712f6092c08180131472281412880b28207004c55740eb814a1554075890318421c2435d80a50aaa01646b7890081d7155402c85bf0ae203ac081810118421c243ed86ee8207243c075857100b23b2c2ee8a4681d7000407280eb020209fc46341018b963bdc3dd40eb8002039413f898281cb0394073c0070149039607280e70ae60a442df854701d62b0426a81010e121c2c3c88a4d044e181c0748af08203308457340eb8026039a074c47b09b21ac400c40e780b215cc417829100b2039c2b989d510e6273461082cd0e12176c2ee86bb13ba268c3dd82871381039e0d180e5800e010a071c89d03f62972070c21b054d036e47781fb10b1035e0818c0c81a3146c23540cd84f6089a064c4f703e607140358fa2818b0e4408a40c381021132060cf0306c20442017c1fb020e03045c486c30d1e191c339837106de06cc01782fa8183135c795857e80fb01f429940bd85de2bca05dc44f0c6902de2ba84fc816b14443b9404d8b92013204fc01f065500162c78004813705942c8409987960f3a049c0591c4902362b68f8481130e442564081894a020442140858a021522040c399094a020441e8547002620fa040c399000e1294021883c80fb005418240739292260420082d080e311ec7854051820e0b42027c2eb0c2901362e78aea807705f420e4015809a) (ReplayFast.packedGroup 6 0x294420b84190dde000c3448a67007a0dc2011c0011546019449c4011801a3644318804f002236cc0118339001a0c0c073804b025d008e2dc85b50c79004602784e50c6216e428f822b001a0044011805f005207b473f8e9d0912026a014c177201e05ba011c52d01de03d44e2401180220544199401180be02cc19983090da60e4c05a400d804600440068029005a015c326845706720eac0008b0680af004427280230b3e16e417582f30a3e0004072869f04da0cd41c980a4801b003400840238022013c011400d80ae16e4179852d0019015e120864d1d3a114c22b88611ee5013e0f1863109ca02cc107402380221394011852d05e6120c0cc8241085d00b65a0853f08ae1932011c01109ca00543188e3b00e200b405d84570dca166c2648d3d03321bdc0cc851f04da0e4c6a280b5094e05e47978315061a008a016c4e500e22de43f1402988a619342da82f30a5a0a046ce4011805a147c008800d00520a042e983330012000414f89390e7a09ac2a18d3918e500a60168011001a36740148001009e015c1c98333094e084c58340578a3e1abc358826d01f61f9a027c02900223674202859f009e09dc1b3404f98f601a2014c011005a1014175804f00520e4c1bd837d1d0e0c3c00e84a71a8a029c02b40298a3e09b41ad835d05d6167c1518029003a12346b6847d1d0e17bc07e83190926015e030820d01cd013e008802d001a147c202859f05223f3400e8277053e0a8c0318cd1009e0c942e3807304da03b40c9848d01be0ce40a080631ada121c393841b02da0efc000805680e700840628e2d033900367b98aff0a3e00342cf82eb0ba6001c4e980f107aa1c544cb80fb01ee08f41a48db901720272008c02d0a3e167c1c6801100e61abc29686b101f63dcc4e98afe80e73f6c6d08db9002d00462cf801100c73ae4317401180c600b4008826f07320e5c1e58405052201cc03b8c3507b201d42e98007002e18b402783db014a0c340b8814105ae127a03bc07b00eb0004199840e80e73afc1f2853f00f6165400083330e7a24e2031c02d002210145b3851f0a5a0a8c13b859f0c3e018c1ae81bd00020ccc181840e80c709bc1b380dd04a90046016851f0b3e0044296861f031a09dc15181c1038638340f0810d10d6262c1818252802300b41c684050b3e018c0088c7b079209dc1b38069832e040a008c4050b3e14b4008819906390046016806306b60d74435852d05d6147c03483af0b7a03ec0fb80110b3501a6016851f073201cc1ad835d10d6167c18782eb045600a414f82a30b363efc075808903ae04b47af4063871a147c2cf86af0e261dc429686b104ee0a7c07d81930b7a21ac2ea859b064a00467df8010805b16c403180690a0a16dc2dc8277005a088c00083490a5a066402780ed01e60e641ed833313da0bfc1018c1c805b16e403182770a0a14242d885b7044600042cf8b07078a1dc4389832f07b60ccc01687e1154501a62dc806300ee0d22031c06918f602b405185b7080a130c067859508961154041801d041e034400383db154613442f684a700c6055c0b6807481a312ac00383db01a23252041c4550b6e130c63d80a30a0a167c1cb852d02122c1c1ed851d054e00a404180bd073212a467d8d0d06162ffa084c51d0be5033e2db8405098601a463d80ad069616e428280cf1b3a111c1cb852d0b360b2c08781f7031a0e645168007053226e4084410f937217cc1cc88f5145a042653e81010bf5033e05184590b32119c232801d0a3a020c15340698b7214142d885b7080a18741c084c302061a342cd80690ff6033c28e82a6820718741ae80698002345c0344101958e15b458440b5894e14da04dca8d15463084384866b038d01f600a807d080a0fe412084e681131c8c2988719041e1ff4242401184720a4405a82eb0022121c1c9847d04da274c19c80df021e0bb470a814107320e6c298805f01061282008c0b50472022413f801105da187429683d4802302d419c80890106164c11c822b015a162c2988e1500e60044296819d0232017c253824f1f99004622b84551ada03ac008809b058d00461f4816101d604b47af8011183d03ae00388c08113164c04482ed08a20a8c21640b584720a4419c8141016a121c1cc839308fa0e6c6b9805f0da609b4259808301be04c407e8593046e3dcc5f283bf11fe12fc00380da816b001c06b8ad914a623044f6803d049102ce11e80b28163176c7474077831a0ca2039c00715b100b6199802c80cb00045c64057924624d448f890b00ae01da02ace090be5008e175871300460152029c0650c3100de0328da4802f005c05a901b0476174c003901b0f26005c596850500f6095c1c686d313a602d434d80f70562265c1cb80550df203ac03980fb0a42014c1ae885d1bca0a8c1ed8cd5173e33bc01b8cf480a70e3436985d30a0a005c05a800720361e4c03d825713a61a6c07b82b1132e03ac1cc805280e70e64704827f00a712a44ad89c4802f174c80d8793071a1b4c4e980070a0a0f5c075869b04d216141de85d30a0a001c1eb901b0f260e3436989d301d61a6c1348053064e0b2453681eb01620d2c0048399145a14e4136822b072e2de44bc805909da1afc7bb8b67002e01cc1358d2881d703dc4cb874502ea210a073c04b000e210a016c02d160d039663d84bc8057))) (q (q (ReplayFast.packedGroup 6 0xe941e580a319ea33e45cf8bf907e20fbc01380d4811709fc02b82070dce31ec175805f00ba022c0618b6701ae028c67a83ef00e9030e341859a8117022c188403f80ae07843fa86e718f60bac01f805f84fe01f44f4403f83c21fd43738c7b009205a40ad805700be166c1d1837b0b16045401f80c1993a020a02fc01904fa1c9a02bc2c103c20364107804b009221ac18383a504fe0062025c1e11de100862ab805e8003012c4a3805d0bb202e42b580190036015c00080210051015e26f860f0145000602e804b128e02e42b58019003617645b887030dc2179432380bb0002015a05dc9db0101000602e8f1301fe0c5c5cb817b147e000202bc0a300e2035c05d805c80432dc438e86db1f2e0774059401b8096251c02e85d9017215ac00c8015023a1c0c37686e109ca101400d83c1048e14042b5855f0b35006e779801a8033006403f8021002a13942028ef301c2015a010c0190096017405c802100ed00ae0c780d680470174010c07300ca0b94015822b0fa9006602e804b017215ac00c8021013a019403980ab06d1008603a804b128e008c038805d01ae028c71f401980ca017402580b90ad600642ec802101563a3405fc23301050066025894700ba01c4175801901ae028c05dc4771a6a01d2025c39b04ca002a000c001009502e60008b028043000401040b58002210a059c00101c500f6000803c8163000458340af80020ada055c0010555029e00085a2814b00042d240a380020f6a050c0011375027e0008632813b00043df409b80021afa048c0010fe5023e0008858811300044d54083800224e203dc001133501de0008a7c80eb000456340738002294a038c00115d501a60008a2280cf000456c4065800227b2031c00111d1018600088c080bf0004485405d80022c2202dc00111a9015600088ee803f000448b40138002229a004c78701ad001e23d80d68003001c009854f00aa007c02d85f31ee60ccc004829f00020d84009883b04d6333202ac055003d000600081f905aa001c02d801300ba090c1998f7319390176000800705aa194c14182df1d02382457f8013066621b202dc01f0002406c704804199ae0de480d821b0b0a09e414f859b088a109c68d80410221007e003801e8027004c496800709d617ca009c0070025015e1c780d280a3130c06b404f871e0172025cd6510e100ce0078b1c804327b41728a52803f004c53a801f004228744f28993006600042df8c6d13a21c44385868f1b02292c07480d70162144c14a804b06d9008650e800104fe0bd200fc01f006621e44cf89e11411007e53a89e50002007c0108c6d0e121aec568899305662afc0c083a901ad008617a8a1c803f0b544108c6d0e1219e473e8a4a802f035c00b80210a0e013c2b48111003e0e3459f8507009e086c2b4840705820106020821d00c61ac4326404f9ee6013c1648587097a01441a389d680a313142d383611c9e0e1c0998288809f007c0108b3f0b0e044410d80410d361324261819509d9007e189802100e2007c34f839f00a21f8a00fc02100e2141c02784c3167e131409285d50042007c038804f0986141c0318b3f098a04947b980f30ab60c92027cb3f009e2d7a028c4070c2d013e0108071009e007c3f7827f0a0e04442ad83af06c1013e78184c9032a18c404840218a0e2cfc1c8840308fe0b0c10d8041004a3c1c780809f03321c6c0c5843c802f035c00b8f3f0b3e01040278021049a0eea027c69f19ad005e00b838d072e035c59f8aff171e0ef410d8041004a013c757858300a213a432680c080a337a4088404f8aca0e0c07c84c880970d2c0fa404984fe0032015c02b0309010e1f4825307720e8a019c2fd008629d417e80430066153c496403385fa010c0008049116e00cc66b840300b607ec33f8ae280670bf402188b7000200cc17e827f1042292c6438d18806700cc11582fd008622dc55f89930a26012c32d8d79116a2792025c06f0535012617e804315f900b606381fd09f5006623d8018805703fc0154029954600040148a97154600b4009402f82260a2a016c007154500a65518007154627fc4d985070a3e08ac4e8402383220c5a008c4db00a1003e589841b162d002e00081011d4a00342a2800b0b3e004423e89ed0b8a179433e8a531a42076407f822b0a3e0e6400786f709561ec42be4011801a27b45288a53020223042818ad8801f0034007801100bd003e0078d9d0016000c006802900460084284839307220de41bd802d0a5e1cd43f584cb00cd00b66a280b51d9a05e2011c00f005200340118059000200b4032891f11aa23bc42c802f122d00b651888931362012454340238016167c1cd84b30046009429789ae8053000419c808e804736743f58001154500462cf80a1051d003e2cf800d0016141429e828e80170034625800d06660004001859f06c21efc67383db0166010400583970222130a005c3331546002c02f8b95043e0f4c21288ef01b6193a005c33300120b74666826b1271000e006859f000602ac1474003802200342cf8d9109ca13b474e80af08a6115c43080b304b6000c2db85b1085e3aac197800e80073a7427684570b360b2c2cf800d015e114c430825b09ca02cc227851f1bee0104216875500460e6405f8001160e30440058003018626fa005c00b0a4e149465e400380b2) (ReplayFast.packedGroup 6 0x21c0078b13162e02840ae820c801b0a44022800b00c202e4008801b00e9002e03b802700e6027c05c801100ea15c404885c109aa0f742f286890dae19cc0058351069e00341b880131dde00b422e806516c225fc01b4013801a009c005807300ee0d3c1a880b90b82004403a8571000601c40488009016a020408987290142017c032803100960fb42308052801b009c005807300ee0d3c1a880b90b82004403a8571000601c4048800903fe080405a808102261ca4050805f00ca00c41f680528017009c04f80b90b8201cc00880750ae213542f2867d1cfa0192004c00d0171001603b8017004e0074004807f00060e5405c8023015e001413c800b005e104404c84ab067233ea004c07509aa005c0138013013a007c03280b90b8201d42b88d2100ee00240344013802e007400183a70032004c2e9850d0b0a14ea009c003002e007400c807100aa02e400980030162013405c84ff003a005c09a8065003e0b94013809f0b8201d4055849700b5007e00b802700e5007600b802700e601dc03280b900f608d46f5866f0cba06d4041401780ca004401f8017017201d42b880bf03b1005e00f80168037170402340178022144c01f807500c201ec02280b900f2005c058854b0105005e0378cd707d61ab405b40118172000c1ca800d812e020a005c005000e02343f1808d000e0142004c0ff0bba010c3e98e2480070194004806700b2000c51685dd0e3a1b046b780708013002402780728013000c033801100c1000e00180090aea01ea004c01b00e9000e00d8025001a029c001800b00120ca2006c01f0036005c115800d0bc6019417282f70ce21b040388067020e3c8a00bcb3f004100360308025003601d400d85710172007400680170a5a0ce4199802b017900960008073003601d403385710ada02e402e806500762cfc030822b09160a8c07f8d631935006e0128029003602e42b5805d0bc6019417280670c8625dc03080ff020a01fc13c80b50d9e0a2a014c01b017215cc00f807a804b006c05c857300f5007e0008072803708f400d806500e2019c0308107015201ca00dc01b00ba15bc000807a80373cfc1cb8041009202c40328029047a018c047801f0f7a00ec334808d1bb609f476c817b0036024c02b8024806b05ec1f580928063189426a8d2103b200c424381a3021605fc4e1400d80ae14b4785400184fe01dc0008035001a012405c827f00ba15ac04d803f00fa019201ac077001a018402480b904fe01742b5809b0b8200d203ec07d010900d603e8034810b1b44034407d8146019a03cc05d0136021202fc471000e1384266864880b7171426a8d5101fe032424a80bb0029013e0068717004f003402f85db009e01e404480b90ae6009c2ed85ab0ae61744032404f80be0264027806708ea01640068227011202e42b985c100b60f7c66b405b8162013c03380b90112152c03e805a809f0034027822680f301640068227099a01e400d82850eba2a12044c00d00f501f602f84cf0bb601f44bf80b880fb003438b405f80f20034113805f011601f404984570bd1017e006822700360a1435880250c9a002200dc05f0112024a006c01b012a01e402480b909aa00341a4827f0b7601744378092812b025413f805c812b025400dc01b00e902562ae8049017200642e0806708ea026469a407d80f2025200dc27f019a006c13b80a500fa10141798b9905b61a143a140a580fe09dc11e848d085a02b40c4846903861d0c373814a803709fc00d40a380ca041c0304055816202e42a580548143001c24a409989c201c2014c5510051025e2ab8028812b131c06b40938992035a046c40301ad022e20380d68113102406b40798322035a02fc48101ad015e24180d68097133425140438bba098201ac589006a366201fc4d700c1009e02285488043004c05c401588be00a2009c57100e90036009801505420d1c01381c104fe00340538015059601741a585d9128e2dc42fd8076802b09fc02e83470026003405c801501ae00845b880970f9e15dc1f5859b08863ff2010c013007e012a00ac27f0026003401f802904f612bc55b80b900ba08fc153806b00860082009c27f068e009c1a58743002a035c08e805d0bb2003400d80b9128e15ac37f86bd128e0ea45348d990025012e13f800d00320e92021c5010ad60fbc352808c807f09fc02e8347004e003405c89470ad6140401f84690e86005408e805e807f09fc02e800d017214042b58947068e0b0401f8b7100ba17641a58225117a15dc2cd846d0982153406b80a507de02cc712403f84fe017400680b90a0215ac4a3827b058208fc00c8059007e0d74435805e807f2bfc19980c0804f010c0f08027007e07cc1a58fb9009209fc05c89470112017404d80190ad6024a021c1e1004e00fc165834b1f7209fc02480b900ba026c00c856b00b2025403b403f8576009e02580270672009c0218347007e05740e1404381160d6c013803f00ae078403c827f00fe084400c816702d6028402180990051028643583a481170ccc013403f83c2083c06c803e80af0124025402783c23bc402b8027007f09fc01f4043823e010a01fc05d001a02e4280856b128e00fc02fced5044900fe050800100b1009e160805703c200fc04582111316032c13f83450092006402f863100ba068c20286e901ae)) (q (ReplayFast.packedGroup 3 0x1dc003800b010e00340328075001201ec01e80610b8a0054037803317d9003600183990009002e00182650009002603d857500e9001e002839b00050016001800d00f60004039800b00c201c401f80b90b82004403a8571013e0d8c36584b5000e01dc4d282cb0e3a1aac322803d1c4a0d3c1a8809100120014007806b00da004c0d680ff007202842cd84a507ae03845b6820d076e10c4644401380ee004403a80b90ae2002c030803f0b82003403d8001013e1c7432286ab00e6000c03883630d9612d4003800f007a38940d4833d1aa20192007c1af006a108a006c00b007a0184008807500060a44037800d0bb6) (ReplayFast.packedGroup 1 0x5000609940028003073200140018001073601d2000c03f000e001400a800100c200f403984fb0dae019433582731bd601741158b3e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28231 : (runProg 6 (evenMask 217) (s28231,get4 s28231 0) p28231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s28231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4749 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z778 48),Z5454,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1903,Z7021,Z1903,Z1903⟩,Z3351⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4978 u63 63) u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 Z1060 85),(R Z5661 u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u121 Z2126 121),(R Z7448 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3610⟩,⟨⟨Z452,(R Z5138 u84 84),Z452,Z452⟩,⟨(R Z1363 u28 28),(R (R Z5859 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),(R Z7787 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩,⟨⟨Z620,(R Z5275 u124 124),Z620,Z620⟩,⟨(R u65 Z1700 65),Z6801,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2850 u56 56) u63 63),(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4837 u63 63) u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z5505 u63 63) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1945 u34 34),(R Z7154 u44 44),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z3390⟩,⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u85 Z1105 85),(R (R Z5704 u63 63) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2212 u44 44),(R Z7525 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3663⟩,⟨⟨Z500,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z500,Z500⟩,⟨Z1386,(R Z6195 u28 28),Z1386,Z1386⟩,Z2613,Z3878⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u98 (R Z1762 u66 66) 98),Z6851,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,(R u57 Z2940 57),Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4900 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z915 u66 66) u90 90),Z5546,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u7 Z1996 7),(R Z7251 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3452⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5746 u63 63) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2339,Z7615,Z2339,Z2339⟩,Z3713⟩,⟨⟨Z546,(R (R Z5199 u90 90) u107 107),Z546,Z546⟩,⟨(R Z1470 u30 30),Z6731,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2663 u116 116),Z4099⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R Z6891 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 (R u57 Z2970 57) 62),Z4490⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4927,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z969,(R Z5609 u96 96),Z969,Z969⟩,⟨(R u48 Z2045 48),(R Z7356 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),(R Z5096 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5805 u107 107) u124 124),Z1235,Z1235⟩,⟨(R u48 Z2402 48),(R Z7735 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3780⟩,⟨⟨Z586,(R (R Z5234 u63 63) u127 127),Z586,Z586⟩,⟨(R (R Z1601 u96 96) u127 127),Z6764,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2743 u21 21),Z4195⟩,⟨⟨(R u71 Z739 71),(R Z5404 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1855 98),(R Z6936 u28 28),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u62 Z3182 62),(R Z4642 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u96 96),Z5467,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1914,(R Z7049 u44 44),Z1914,Z1914⟩,Z3357⟩,⟨⟨(R u7 Z304 7),(R Z4986 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5671 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R Z2157 u34 34) u44 44),Z7468,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,Z3615⟩,⟨⟨Z461,(R Z5144 u84 84),Z461,Z461⟩,⟨Z1370,(R (R (R Z5871 u63 63) u124 124) u127 127),Z1370,Z1370⟩,⟨(R u121 Z2541 121),Z7824,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨Z628,Z5288,Z628,Z628⟩,⟨(R u98 Z1739 98),Z6813,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u120 Z2855 120),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4853,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5512 u96 96) u107 107),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u98 Z1957 98),Z7173,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3422⟩,⟨⟨(R u71 Z329 71),(R (R Z5020 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z5713,Z1129,Z1129⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7578 u28 28),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3675⟩,⟨⟨Z515,(R Z5179 u84 84),Z515,Z515⟩,⟨Z1390,(R (R Z6555 u28 28) u44 44),Z1390,Z1390⟩,(R u52 Z2623 52),Z3919⟩,⟨⟨Z657,(R (R Z5346 u90 90) u96 96),Z657,Z657⟩,⟨Z1767,Z6866,Z1767,Z1767⟩,(R u57 Z2945 57),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z4906 u84 84),Z158,Z158⟩,⟨Z935,(R (R Z5565 u63 63) u127 127),Z935,Z935⟩,⟨(R u71 Z2012 71),Z7273,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3469⟩,⟨⟨(R u71 Z361 71),(R Z5067 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5756 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7627 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3722⟩,⟨⟨Z557,(R (R Z5206 u90 90) u124 124),Z557,Z557⟩,⟨(R (R Z1496 u94 94) u125 125),Z6737,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u52 Z2669 52),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5378 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),Z6896,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3020 57),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4942 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R (R Z5616 u63 63) u96 96) u127 127),Z976,Z976⟩,⟨(R u120 Z2068 120),(R Z7392 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3563⟩,⟨⟨(R u1 Z398 1),(R (R Z5113 u84 84) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7740 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3801⟩,⟨⟨Z590,(R Z5239 u96 96),Z590,Z590⟩,⟨(R Z1605 u127 127),Z6782,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2766 u118 118) u125 125),Z4223⟩,⟨⟨(R u71 Z746 71),(R (R Z5413 u90 90) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1869 u116 116),Z6960,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3318,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4794 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5475 u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1922 u69 69),(R Z7078 u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3375⟩,⟨⟨(R u7 Z309 7),Z4997,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R (R Z5686 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u98 Z2171 98),(R Z7475 u44 44),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3620⟩,⟨⟨Z473,(R Z5151 u84 84),Z473,Z473⟩,⟨Z1375,Z6039,Z1375,Z1375⟩,⟨(R u121 Z2548 121),(R Z7837 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨Z635,(R Z5301 u124 124),Z635,Z635⟩,⟨(R u98 Z1744 98),Z6834,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R Z2877 u127 127),(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,(R Z5530 u124 124),Z877,Z877⟩,⟨(R u7 Z1981 7),(R Z7192 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3428⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5035 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5723 u107 107) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R Z7592 u28 28),Z2310,Z2310⟩,Z3690⟩,⟨⟨Z522,(R (R Z5185 u84 84) u124 124),Z522,Z522⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6716,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2652,Z4002⟩,⟨⟨(R Z677 u30 30),(R (R Z5361 u90 90) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1788,Z6875,Z1788,Z1788⟩,(R u121 Z2955 121),(R Z4446 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4911 u84 84),Z163,Z163⟩,⟨Z942,(R (R Z5583 u63 63) u127 127),Z942,Z942⟩,⟨(R u71 Z2019 71),(R Z7287 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501⟩,⟨⟨(R u71 Z365 71),(R (R Z5073 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R (R Z5778 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u62 Z2356 62),(R Z7692 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3739⟩,⟨⟨Z578,Z5211,Z578,Z578⟩,⟨Z1556,Z6743,Z1556,Z1556⟩,(R u52 Z2676 52),(R Z4151 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5384 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1828 52),(R Z6907 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z3034 57),Z4567⟩⟩,⟨⟨⟨Z268,(R (R Z4950 u90 90) u124 124),Z268,Z268⟩,⟨(R u52 Z983 52),(R (R Z5630 u96 96) u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2083,(R Z7413 u28 28),Z2083,Z2083⟩,Z3569⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5831 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2463 48),(R Z7753 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3820⟩,⟨⟨Z594,Z5258,Z594,Z594⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6787,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2789 62),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z754,Z5425,Z754,Z754⟩,⟨Z1885,(R Z6992 u28 28),Z1885,Z1885⟩,Z3323,(R (R Z4718 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4812 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z5487 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z7132 u28 28),Z1928,Z1928⟩,Z3384⟩,⟨⟨(R u7 Z316 7),Z5004,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5698,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z2204,(R Z7491 u28 28),Z2204,Z2204⟩,Z3647⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1379,Z6067,Z1379,Z1379⟩,(R u52 Z2573 52),Z3874⟩,⟨⟨Z644,(R (R Z5309 u63 63) u127 127),Z644,Z644⟩,⟨(R u98 Z1752 98),(R Z6842 u28 28),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u128 (R u120 Z2924 120) 128),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z5537,Z897,Z897⟩,⟨(R u7 Z1990 7),Z7199,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443⟩,⟨⟨(R u7 Z337 7),Z5047,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5738,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2320,Z7602,Z2320,Z2320⟩,Z3707⟩,⟨⟨(R Z541 u107 107),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z6725,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2658,Z4062⟩,⟨⟨Z683,(R Z5365 u90 90),Z683,Z683⟩,⟨Z1792,Z6886,Z1792,Z1792⟩,(R u121 Z2962 121),Z4470⟩⟩,⟨⟨⟨Z185,(R (R Z4919 u84 84) u124 124),Z185,Z185⟩,⟨(R Z964 u84 84),(R Z5598 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2024,Z7304,Z2024,Z2024⟩,Z3528⟩,⟨⟨(R u71 Z369 71),(R Z5088 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5788 u63 63) u124 124) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2365 62),Z7713,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3760⟩,⟨⟨Z582,Z5218,Z582,Z582⟩,⟨(R Z1579 u63 63),Z6751,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u52 Z2686 52),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5393 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1848 98),Z6925,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z4960,Z287,Z287⟩,⟨(R u85 Z1053 85),(R (R Z5648 u96 96) u124 124),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u57 Z2099 57),(R Z7434 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3591⟩,⟨⟨(R u65 Z430 65),(R Z5133 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5853,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z7760 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3824⟩,⟨⟨Z598,(R Z5266 u124 124),Z598,Z598⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6792,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2838,(R Z4274 u90 90)⟩,⟨⟨(R u48 Z773 48),(R Z5437 u96 96),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1898,(R Z6998 u28 28),Z1898,Z1898⟩,Z3331,(R Z4733 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4750 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z779,Z5456,Z779,Z779⟩,⟨Z1905,(R Z7023 u44 44),Z1905,Z1905⟩,Z3352⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z4979 u96 96),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 Z1064 85),(R (R Z5662 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u121 Z2128 121),(R (R Z7449 u28 28) u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3611⟩,⟨⟨Z453,(R (R Z5139 u84 84) u107 107),Z453,Z453⟩,⟨(R Z1364 u28 28),(R (R (R Z5862 u63 63) u124 124) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),(R Z7819 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3840⟩,⟨⟨Z621,(R (R Z5276 u63 63) u127 127),Z621,Z621⟩,⟨(R u65 Z1701 65),Z6807,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2851 u63 63),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u34 34),Z7155,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z3412⟩,⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1108 85),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2213 u44 44),(R (R Z7527 u28 28) u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3670⟩,⟨⟨Z503,(R (R Z5170 u84 84) u124 124),Z503,Z503⟩,⟨Z1387,(R Z6363 u28 28),Z1387,Z1387⟩,(R u52 Z2616 52),Z3879⟩,⟨⟨Z652,(R (R (R Z5339 u63 63) u90 90) u127 127),Z652,Z652⟩,⟨(R u98 (R Z1763 u66 66) 98),Z6853,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,(R u57 Z2941 57),Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5549 u124 124),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z7253 u28 28) u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3454⟩,⟨⟨(R u7 Z342 7),(R (R Z5057 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5748 u124 124),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7622,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3715⟩,⟨⟨Z547,(R Z5200 u90 90),Z547,Z547⟩,⟨(R (R Z1472 u21 21) u30 30),Z6732,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,(R Z2664 u116 116),Z4102⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5374 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1814,Z6892,Z1814,Z1814⟩,(R u62 (R u57 Z2971 57) 62),Z4494⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4931,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z971,(R Z5611 u96 96),Z971,Z971⟩,⟨(R Z2053 u56 56),(R (R Z7358 u28 28) u44 44),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3546⟩,⟨⟨(R u1 Z392 1),(R Z5097 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2408 48),(R Z7736 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3793⟩,⟨⟨Z587,(R Z5236 u96 96),Z587,Z587⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6769 u28 28),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2744 u21 21),Z4199⟩,⟨⟨(R u71 Z740 71),(R (R Z5406 u90 90) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1857 98),Z6939,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u62 Z3191 62),(R (R Z4646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u112 112),(R Z5471 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1919 u69 69),(R Z7064 u44 44),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3359⟩,⟨⟨(R u7 Z305 7),(R (R Z4989 u96 96) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5672 u107 107),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z2159 u44 44),Z7469,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3616⟩,⟨⟨Z462,(R (R Z5146 u84 84) u124 124),Z462,Z462⟩,⟨Z1372,Z5971,Z1372,Z1372⟩,⟨(R u121 Z2542 121),Z7826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z629,(R Z5290 u124 124),Z629,Z629⟩,⟨(R u98 Z1740 98),(R Z6814 u44 44),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R u120 Z2857 120),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5515 u96 96),Z864,Z864⟩,⟨(R u98 Z1963 98),(R Z7178 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3424⟩,⟨⟨(R u71 Z330 71),(R Z5021 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5715 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7588 u28 28),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3677⟩,⟨⟨Z517,(R (R Z5181 u84 84) u124 124),Z517,Z517⟩,⟨Z1391,Z6713,Z1391,Z1391⟩,Z2625,(R Z3939 u107 107)⟩,⟨⟨Z663,(R (R (R Z5350 u90 90) u96 96) u124 124),Z663,Z663⟩,⟨Z1770,Z6869,Z1770,Z1770⟩,(R u57 Z2946 57),(R Z4422 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z4908 u84 84) u96 96),Z159,Z159⟩,⟨Z938,(R (R Z5576 u63 63) u127 127),Z938,Z938⟩,⟨(R u71 Z2013 71),(R Z7274 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3471⟩,⟨⟨(R u71 Z362 71),(R Z5069 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1182,Z1182⟩,⟨(R Z2347 u125 125),Z7631,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3733⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1553,(R Z6738 u28 28),Z1553,Z1553⟩,(R u52 Z2670 52),(R Z4131 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5380 u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R Z6897 u44 44),Z1818,Z1818⟩,(R u57 Z3021 57),(R Z4518 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4946 u90 90),Z247,Z247⟩,⟨(R u52 Z977 52),(R (R Z5619 u96 96) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u120 Z2072 120),Z7404,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3564⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7749 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3805⟩,⟨⟨Z591,(R Z5241 u96 96),Z591,Z591⟩,⟨Z1614,(R Z6783 u28 28),Z1614,Z1614⟩,(R u62 Z2777 62),Z4231⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z6961 u28 28),Z1871,Z1871⟩,Z3319,(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4797 u90 90) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5479 u107 107) u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1923 u69 69),Z7096,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3376⟩,⟨⟨(R u7 Z312 7),(R Z5000 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z5693,Z1088,Z1088⟩,⟨(R u98 Z2177 98),(R Z7479 u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3642⟩,⟨⟨Z479,(R Z5152 u84 84),Z479,Z479⟩,⟨Z1376,Z6043,Z1376,Z1376⟩,⟨(R u121 Z2550 121),(R Z7843 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩,⟨⟨Z637,(R (R Z5302 u63 63) u127 127),Z637,Z637⟩,⟨(R u98 Z1746 98),(R Z6835 u44 44),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u128 (R u120 Z2912 120) 128),Z4322⟩⟩,⟨⟨⟨Z88,Z4864,Z88,Z88⟩,⟨Z879,(R (R Z5531 u63 63) u127 127),Z879,Z879⟩,⟨(R u7 Z1984 7),Z7193,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3430⟩,⟨⟨Z334,Z5043,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5728,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2316,(R (R Z7593 u28 28) u44 44),Z2316,Z2316⟩,Z3691⟩,⟨⟨Z525,(R (R (R Z5186 u63 63) u84 84) u127 127),Z525,Z525⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z6718,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,Z2655,(R Z4014 u107 107)⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1789,(R Z6878 u44 44),Z1789,Z1789⟩,(R u121 Z2956 121),(R Z4454 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4915 u84 84),Z164,Z164⟩,⟨Z943,(R (R (R Z5586 u63 63) u124 124) u127 127),Z943,Z943⟩,⟨(R u71 Z2021 71),Z7298,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R (R Z5077 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R (R Z5782 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u62 (R u48 Z2360 48) 62),(R (R Z7693 u28 28) u44 44),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3756⟩,⟨⟨Z579,(R Z5213 u107 107),Z579,Z579⟩,⟨Z1564,(R Z6744 u44 44),Z1564,Z1564⟩,(R u52 Z2680 52),(R Z4159 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5386 u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1837 52),Z6910,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z3059 121),Z4574⟩⟩,⟨⟨⟨Z269,(R (R (R Z4951 u63 63) u90 90) u127 127),Z269,Z269⟩,⟨(R u52 Z986 52),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u57 Z2086 57),Z7416,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3570⟩,⟨⟨(R u65 Z424 65),(R Z5127 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5833 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R Z7755 u28 28) u44 44),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3821⟩,⟨⟨Z595,Z5260,Z595,Z595⟩,⟨Z1659,Z6788,Z1659,Z1659⟩,(R u62 Z2790 62),(R Z4266 u90 90)⟩,⟨⟨Z758,(R Z5431 u96 96),Z758,Z758⟩,⟨Z1893,(R Z6994 u28 28),Z1893,Z1893⟩,Z3325,(R (R (R Z4729 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4825 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z843 65) 85),Z5495,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1933,(R (R Z7133 u28 28) u44 44),Z1933,Z1933⟩,Z3385⟩,⟨⟨(R u7 Z317 7),Z5006,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5700 u124 124),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z2207,Z7496,Z2207,Z2207⟩,Z3649⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z5159 u84 84) u107 107),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1381,Z6075,Z1381,Z1381⟩,(R Z2585 u34 34),Z3875⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5312 u63 63) u124 124) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u98 Z1755 98),(R Z6843 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4882 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5540 u124 124),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z7217 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445⟩,⟨⟨(R u7 Z338 7),(R (R Z5050 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5739,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,Z7612,Z2332,Z2332⟩,Z3708⟩,⟨⟨(R Z543 u107 107),(R Z5193 u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1447,Z6726,Z1447,Z1447⟩,(R Z2660 u116 116),Z4067⟩,⟨⟨Z689,(R Z5367 u90 90),Z689,Z689⟩,⟨Z1794,Z6887,Z1794,Z1794⟩,(R u121 Z2963 121),Z4474⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z966 u84 84),(R (R Z5599 u96 96) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2030,(R Z7310 u28 28),Z2030,Z2030⟩,Z3530⟩,⟨⟨(R u71 Z370 71),(R Z5090 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1212 120),(R Z5791 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2367 62),(R Z7714 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3762⟩,⟨⟨Z583,(R Z5220 u124 124),Z583,Z583⟩,⟨Z1590,(R Z6754 u28 28),Z1590,Z1590⟩,(R (R u52 Z2689 52) u56 56),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5395 u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1849,Z6926,Z1849,Z1849⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4964 u124 124),Z288,Z288⟩,⟨(R u85 Z1054 85),(R (R (R Z5649 u63 63) u96 96) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u121 Z2115 121),Z7437,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3593⟩,⟨⟨(R u65 Z431 65),(R Z5134 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5855 u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R Z7763 u28 28) u44 44),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3825⟩,⟨⟨Z599,(R (R Z5267 u63 63) u127 127),Z599,Z599⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6793,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R Z2846 u56 56) u63 63),(R Z4275 u90 90)⟩,⟨⟨(R u48 Z774 48),Z5446,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1899,Z7016,Z1899,Z1899⟩,Z3333,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4753 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z5459,Z785,Z785⟩,⟨Z1908,(R Z7031 u44 44),Z1908,Z1908⟩,Z3353⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z4983 u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1067 85),Z5667,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z2131 u107 107),(R Z7450 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3613⟩,⟨⟨Z456,(R Z5142 u84 84),Z456,Z456⟩,⟨Z1368,(R (R Z5865 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2535 121),Z7822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨Z625,(R (R Z5283 u107 107) u124 124),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z6808 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2852 120),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4847 u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u65 Z853 65),(R Z5509 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u34 34),(R Z7163 u44 44),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3413⟩,⟨⟨(R u71 Z327 71),Z5017,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5711,Z1114,Z1114⟩,⟨Z2283,Z7547,Z2283,Z2283⟩,Z3671⟩,⟨⟨Z512,(R (R (R Z5171 u63 63) u84 84) u127 127),Z512,Z512⟩,⟨Z1388,(R Z6409 u28 28),Z1388,Z1388⟩,(R u52 Z2619 52),Z3881⟩,⟨⟨Z653,(R (R Z5341 u90 90) u96 96),Z653,Z653⟩,⟨(R u98 (R Z1764 u66 66) 98),Z6864,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,(R u57 Z2943 57),Z4407⟩⟩,⟨⟨⟨Z141,(R Z4904 u84 84),Z141,Z141⟩,⟨Z926,(R (R Z5550 u63 63) u127 127),Z926,Z926⟩,⟨(R u71 Z2007 71),(R Z7254 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R Z5058 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5749 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7623 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3716⟩,⟨⟨Z548,(R Z5202 u90 90),Z548,Z548⟩,⟨(R u85 Z1484 85),Z6733,(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2665,Z4106⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5376 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1815 u107 107),Z6894,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 (R u57 Z2972 57) 62),Z4498⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R Z5613 u96 96),Z973,Z973⟩,⟨(R u120 Z2059 120),(R Z7359 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3547⟩,⟨⟨(R u1 Z395 1),(R Z5098 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R (R Z5809 u107 107) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7737 u28 28) u44 44),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3794⟩,⟨⟨Z588,(R Z5237 u96 96),Z588,Z588⟩,⟨(R (R Z1603 u96 96) u127 127),Z6774,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u85 Z2761 85),Z4211⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1859 98),(R Z6942 u44 44),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4771 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5472 u63 63) u127 127),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1920 u69 69),(R Z7072 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3372⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z7470 u44 44),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3618⟩,⟨⟨Z467,(R (R (R Z5147 u63 63) u84 84) u127 127),Z467,Z467⟩,⟨Z1373,Z6029,Z1373,Z1373⟩,⟨(R u121 Z2544 121),(R Z7827 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3861⟩,⟨⟨Z631,(R (R Z5291 u63 63) u127 127),Z631,Z631⟩,⟨(R u98 Z1741 98),(R Z6829 u28 28),(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R u120 Z2858 120),Z4313⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4857 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z869,(R Z5517 u96 96),Z869,Z869⟩,⟨(R (R Z1974 u110 110) u118 118),Z7179,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3425⟩,⟨⟨(R u71 Z331 71),(R (R Z5027 u107 107) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7590 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3679⟩,⟨⟨Z518,(R (R (R Z5182 u63 63) u84 84) u127 127),Z518,Z518⟩,⟨Z1392,Z6714,Z1392,Z1392⟩,Z2632,Z3974⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1773,(R Z6870 u44 44),Z1773,Z1773⟩,(R u57 Z2947 57),(R Z4430 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4909 u84 84),Z161,Z161⟩,⟨Z940,(R (R Z5580 u63 63) u127 127),Z940,Z940⟩,⟨(R u71 Z2016 71),(R Z7279 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3489⟩,⟨⟨(R u71 Z363 71),(R (R Z5071 u84 84) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R (R Z5767 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7688 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3735⟩,⟨⟨Z573,Z5208,Z573,Z573⟩,⟨Z1554,Z6741,Z1554,Z1554⟩,(R u52 Z2674 52),(R Z4142 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1824 52),Z6898,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z3022 57),Z4531⟩⟩,⟨⟨⟨Z265,(R Z4947 u90 90),Z265,Z265⟩,⟨(R u52 Z980 52),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u120 Z2075 120),(R Z7407 u44 44),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3566⟩,⟨⟨(R u65 Z418 65),(R (R Z5122 u84 84) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5826 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z7750 u28 28) u44 44),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3806⟩,⟨⟨Z592,(R (R (R Z5246 u63 63) u96 96) u127 127),Z592,Z592⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6784,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 Z2780 62),(R Z4255 u90 90)⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1873,Z6964,Z1873,Z1873⟩,Z3321,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R (R Z5480 u63 63) u107 107) u127 127),Z811,Z811⟩,⟨Z1924,(R Z7097 u28 28),Z1924,Z1924⟩,Z3380⟩,⟨⟨(R u7 Z314 7),(R (R Z5001 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1089,(R Z5696 u124 124),Z1089,Z1089⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7483 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3644⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z5153 u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1377,Z6047,Z1377,Z1377⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨Z638,(R (R Z5306 u63 63) u127 127),Z638,Z638⟩,⟨(R u98 Z1749 98),(R Z6839 u28 28),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u128 (R u120 Z2913 120) 128),Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z5532,Z882,Z882⟩,⟨(R u7 Z1986 7),Z7195,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3433⟩,⟨⟨(R u7 Z335 7),(R Z5045 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5730 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2318,(R Z7594 u28 28),Z2318,Z2318⟩,Z3694⟩,⟨⟨Z531,(R (R Z5188 u84 84) u124 124),Z531,Z531⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z6720,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,Z2656,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z679,(R Z5363 u90 90),Z679,Z679⟩,⟨Z1790,Z6884,Z1790,Z1790⟩,(R u121 Z2957 121),(R (R (R Z4466 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z165,(R Z4916 u84 84),Z165,Z165⟩,⟨Z958,(R Z5592 u96 96),Z958,Z958⟩,⟨(R u71 Z2022 71),Z7300,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3505⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u56 56),(R Z5784 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z7694 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3758⟩,⟨⟨Z580,Z5214,Z580,Z580⟩,⟨Z1574,Z6745,Z1574,Z1574⟩,(R u52 Z2681 52),(R Z4166 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1845 98),(R Z6913 u44 44),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z4957 u107 107),Z270,Z270⟩,⟨(R u52 Z989 52),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u57 Z2089 57),(R Z7419 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3572⟩,⟨⟨(R u65 Z427 65),(R Z5130 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5834 u63 63) u127 127),Z1296,Z1296⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z7756 u28 28),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3822⟩,⟨⟨Z596,Z5262,Z596,Z596⟩,⟨(R u1 Z1672 1),(R Z6789 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2792 62),(R Z4270 u90 90)⟩,⟨⟨(R u48 Z768 48),(R (R Z5434 u96 96) u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1894,(R Z6995 u28 28),Z1894,Z1894⟩,Z3326,(R (R (R Z4730 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4832 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5498 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1934,(R Z7134 u28 28),Z1934,Z1934⟩,Z3386⟩,⟨⟨(R u71 Z319 71),(R Z5010 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R (R Z5701 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2209,(R Z7512 u28 28),Z2209,Z2209⟩,Z3651⟩,⟨⟨Z493,(R (R Z5160 u84 84) u107 107),Z493,Z493⟩,⟨Z1384,(R Z6087 u44 44),Z1384,Z1384⟩,(R u98 Z2596 98),Z3876⟩,⟨⟨(R Z647 u69 69),(R Z5319 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z6844 u28 28) u44 44),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,(R u57 Z2938 57),Z4379⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4893 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5541 u63 63) u127 127),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u7 Z1993 7),Z7220,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3446⟩,⟨⟨(R u7 Z339 7),(R Z5052 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5741 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,Z7613,Z2334,Z2334⟩,Z3710⟩,⟨⟨(R Z544 u107 107),(R (R Z5195 u90 90) u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1459,(R Z6727 u44 44),Z1459,Z1459⟩,(R Z2661 u116 116),Z4074⟩,⟨⟨(R Z700 u110 110),(R Z5369 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1797,Z6888,Z1797,Z1797⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4921 u90 90),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z967 u84 84),(R (R Z5606 u96 96) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 Z2032 48),(R Z7322 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3531⟩,⟨⟨Z386,(R Z5091 u84 84),Z386,Z386⟩,⟨(R u120 Z1224 120),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2368 62),(R Z7723 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3763⟩,⟨⟨Z584,(R (R Z5221 u63 63) u127 127),Z584,Z584⟩,⟨Z1591,Z6759,Z1591,Z1591⟩,Z2719,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1851,Z6927,Z1851,Z1851⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z4965 u63 63) u127 127),Z289,Z289⟩,⟨(R u85 Z1056 85),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u121 Z2117 121),(R Z7446 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3596⟩,⟨⟨Z436,(R (R Z5136 u84 84) u124 124),Z436,Z436⟩,⟨Z1341,(R (R Z5856 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2507,(R (R Z7765 u28 28) u44 44),Z2507,Z2507⟩,Z3830⟩,⟨⟨Z609,Z5271,Z609,Z609⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6795,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R Z2848 u56 56),(R Z4282 u90 90)⟩,⟨⟨(R u48 Z776 48),Z5449,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1900,Z7017,Z1900,Z1900⟩,Z3337,Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4755 u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z795,(R (R Z5463 u63 63) u127 127),Z795,Z795⟩,⟨Z1911,(R Z7043 u28 28),Z1911,Z1911⟩,Z3355⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z4985 u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5670 u124 124),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2136,Z7454,Z2136,Z2136⟩,Z3614⟩,⟨⟨Z459,(R Z5143 u84 84),Z459,Z459⟩,⟨Z1369,(R (R (R Z5868 u63 63) u124 124) u127 127),Z1369,Z1369⟩,⟨(R u121 Z2538 121),(R Z7823 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3858⟩,⟨⟨Z626,(R (R (R Z5284 u63 63) u107 107) u127 127),Z626,Z626⟩,⟨(R u65 Z1704 65),Z6811,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2854 120),(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4848 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5511 u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u98 Z1951 98),(R Z7167 u44 44),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3415⟩,⟨⟨(R u71 Z328 71),(R Z5019 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5712,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7548 u44 44),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3672⟩,⟨⟨Z514,(R Z5178 u84 84),Z514,Z514⟩,⟨Z1389,(R Z6411 u28 28),Z1389,Z1389⟩,(R u52 Z2620 52),Z3899⟩,⟨⟨Z654,(R (R Z5342 u90 90) u96 96),Z654,Z654⟩,⟨Z1765,(R Z6865 u44 44),Z1765,Z1765⟩,(R u57 Z2944 57),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z4905 u84 84) u90 90),Z156,Z156⟩,⟨Z928,(R (R (R Z5558 u63 63) u107 107) u127 127),Z928,Z928⟩,⟨(R u71 Z2010 71),Z7262,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3458⟩,⟨⟨(R u7 Z344 7),(R (R Z5064 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7626,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3719⟩,⟨⟨Z551,(R Z5204 u90 90),Z551,Z551⟩,⟨(R u85 Z1487 85),Z6735,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2668 52),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z705,(R Z5377 u90 90),Z705,Z705⟩,⟨(R Z1816 u107 107),Z6895,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3018,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4936 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z974 52),(R (R Z5615 u96 96) u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u120 Z2062 120),Z7378,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3550⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7738 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3795⟩,⟨⟨Z589,(R (R Z5238 u96 96) u107 107),Z589,Z589⟩,⟨(R (R Z1604 u96 96) u127 127),Z6780,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u85 Z2764 85),Z4215⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1862,(R Z6955 u44 44),Z1862,Z1862⟩,Z3317,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4783 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5473 u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1921 u69 69),Z7075,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3373⟩,⟨⟨(R u7 Z308 7),Z4992,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5685 u124 124),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u98 Z2164 98),Z7471,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3619⟩,⟨⟨Z470,(R (R Z5148 u84 84) u107 107),Z470,Z470⟩,⟨Z1374,Z6031,Z1374,Z1374⟩,⟨(R u121 Z2547 121),Z7831,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨Z632,Z5299,Z632,Z632⟩,⟨(R u98 Z1743 98),Z6832,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2863,Z4315⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4858 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R (R (R Z5520 u63 63) u96 96) u127 127),Z875,Z875⟩,⟨Z1977,(R Z7184 u44 44),Z1977,Z1977⟩,Z3427⟩,⟨⟨(R u71 Z332 71),(R Z5034 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5720 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R Z7591 u28 28),Z2295,Z2295⟩,Z3689⟩,⟨⟨Z519,(R Z5183 u84 84),Z519,Z519⟩,⟨Z1393,Z6715,Z1393,Z1393⟩,Z2651,(R Z3978 u84 84)⟩,⟨⟨(R Z676 u30 30),(R Z5357 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1787,(R Z6874 u44 44),Z1787,Z1787⟩,(R u57 Z2948 57),(R (R Z4434 u96 96) u107 107)⟩⟩,⟨⟨⟨Z162,(R Z4910 u84 84),Z162,Z162⟩,⟨Z941,(R Z5582 u124 124),Z941,Z941⟩,⟨(R u71 Z2018 71),(R Z7283 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3498⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,Z5775,Z1193,Z1193⟩,⟨(R u62 Z2354 62),(R Z7691 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3737⟩,⟨⟨Z576,(R Z5209 u96 96),Z576,Z576⟩,⟨Z1555,Z6742,Z1555,Z1555⟩,(R u52 Z2675 52),(R Z4147 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5382 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,Z6900,Z1825,Z1825⟩,(R u57 Z3032 57),Z4566⟩⟩,⟨⟨⟨Z267,(R Z4948 u90 90),Z267,Z267⟩,⟨Z982,(R Z5626 u96 96),Z982,Z982⟩,⟨(R Z2078 u112 112),Z7412,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3568⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z5827 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7751 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3818⟩,⟨⟨Z593,(R (R Z5257 u63 63) u127 127),Z593,Z593⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6786,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 Z2781 62),(R Z4259 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5418 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,Z6985,Z1879,Z1879⟩,Z3322,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4802,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1927,(R Z7130 u28 28),Z1927,Z1927⟩,Z3382⟩,⟨⟨(R u7 Z315 7),Z5002,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1097 u21 21) u30 30),(R (R Z5697 u63 63) u127 127),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z2200,Z7490,Z2200,Z2200⟩,Z3645⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5155 u84 84) u124 124),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1378,(R Z6063 u28 28),Z1378,Z1378⟩,Z2560,Z3873⟩,⟨⟨Z641,(R Z5308 u124 124),Z641,Z641⟩,⟨(R u98 Z1750 98),(R Z6841 u28 28),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u120 Z2914 120),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4874 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z887,Z5534,Z887,Z887⟩,⟨(R u7 Z1987 7),(R Z7198 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3441⟩,⟨⟨(R u7 Z336 7),(R (R Z5046 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5731 u63 63) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2319,(R Z7596 u28 28),Z2319,Z2319⟩,Z3696⟩,⟨⟨Z540,(R (R (R Z5189 u63 63) u84 84) u127 127),Z540,Z540⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z6721 u28 28),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,Z2657,Z4055⟩,⟨⟨Z680,(R (R Z5364 u90 90) u107 107),Z680,Z680⟩,⟨Z1791,Z6885,Z1791,Z1791⟩,(R u121 Z2961 121),(R (R (R Z4467 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4917 u84 84),Z166,Z166⟩,⟨Z961,(R (R (R Z5597 u63 63) u96 96) u127 127),Z961,Z961⟩,⟨(R u71 Z2023 71),(R Z7303 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3506⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R (R Z5785 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7698,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3759⟩,⟨⟨Z581,Z5216,Z581,Z581⟩,⟨(R Z1578 u63 63),Z6749,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u52 Z2682 52),(R Z4170 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5391 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1846 98),(R Z6922 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z271,Z4958,Z271,Z271⟩,⟨(R u85 Z1051 85),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u57 Z2095 57),Z7420,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3589⟩,⟨⟨(R u65 Z428 65),(R Z5132 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5837 u63 63) u124 124) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u48 Z2478 48) u64 64),(R (R Z7759 u28 28) u44 44),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3823⟩,⟨⟨Z597,Z5264,Z597,Z597⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6790,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2825,(R Z4271 u90 90)⟩,⟨⟨(R u48 Z771 48),(R Z5435 u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1897,(R (R Z6997 u28 28) u44 44),Z1897,Z1897⟩,Z3328,(R (R (R Z4731 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4836 u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z5502 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1940,Z7153,Z1940,Z1940⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R (R Z5011 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 Z1103 85),(R Z5703 u124 124),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z2210 u44 44),(R Z7522 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3661⟩,⟨⟨Z499,(R (R (R Z5163 u84 84) u107 107) u124 124),Z499,Z499⟩,⟨Z1385,Z6099,Z1385,Z1385⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3877⟩,⟨⟨(R Z649 u69 69),(R Z5321 u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z6845 u28 28),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,(R u57 Z2939 57),Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4897 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5545,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7250 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3449⟩,⟨⟨(R u7 Z340 7),(R (R Z5053 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5742 u63 63) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2336,(R Z7614 u44 44),Z2336,Z2336⟩,Z3712⟩,⟨⟨(R Z545 u107 107),(R Z5197 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6728,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R Z2662 u116 116),Z4098⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5371 u90 90) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1803,Z6890,Z1803,Z1803⟩,(R u62 (R u57 Z2966 57) 62),Z4482⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4922,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z968 u84 84),(R (R (R Z5607 u63 63) u96 96) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u48 Z2041 48),(R Z7353 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3534⟩,⟨⟨Z387,(R Z5092 u84 84),Z387,Z387⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5802 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2401,(R Z7734 u28 28),Z2401,Z2401⟩,Z3778⟩,⟨⟨Z585,Z5230,Z585,Z585⟩,⟨(R Z1600 u96 96),(R Z6760 u44 44),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2741 u21 21),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5403 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1853,(R Z6928 u44 44),Z1853,Z1853⟩,(R u62 Z3181 62),Z4626⟩⟩,⟨⟨⟨Z293,Z4973,Z293,Z293⟩,⟨(R u85 Z1058 85),Z5658,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u121 Z2119 121),(R Z7447 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3609⟩,⟨⟨Z440,(R (R (R Z5137 u63 63) u84 84) u127 127),Z440,Z440⟩,⟨Z1358,(R Z5858 u124 124),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z7777,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨Z618,Z5273,Z618,Z618⟩,⟨(R u65 Z1698 65),(R Z6796 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2849 u56 56) u63 63),(R Z4283 u90 90)⟩,⟨⟨(R u48 Z777 48),(R (R Z5453 u63 63) u127 127),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1902,(R Z7018 u44 44),Z1902,Z1902⟩,Z3341,Z4747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28231 ok28231)
