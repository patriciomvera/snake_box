import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 101165136936982) (lf 90117)) (node (lf 15235113123) (lf 1026904284635398168) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1035947767908483124) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304034852) (lf 1071933685383413772) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 891803992664358950) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 8486529178191163850776) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1117019159478976566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248690353) (lf 134702925807678) (lf 17248690353) (lf 17248690353))) (node (node (lf 11879456905) (lf 112155286732807) (lf 8781541999571487998020) (lf 11879456905)) (node (lf 3557187603) (lf 1008922871206674472) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 1117012562409111616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105589) (lf 828759097586614280) (lf 2105589) (lf 2105589))) (node (node (lf 101165338624136) (lf 9329164352) (lf 101165338624136) (lf 101165338624136)) (node (lf 175926223028272) (lf 9150566939844758159404) (lf 175926223028272) (lf 175926223028272)) (node (lf 794717) (lf 9150593983432754987092) (lf 794717) (lf 794717)) (node (lf 3227943) (lf 747674509863337996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3244383) (lf 765696604954247194) (lf 1204359)) (node (lf 125355869642914) (lf 1116976278525083672) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 954865381221548086) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 1103512760522489876) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95117487743109) (lf 1116976279532273688) (lf 101166881767472) (lf 95117487743109)) (node (lf 103915460059277) (lf 112155286732840) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 9150485882748046737466) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 1103512764549021776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 136348770959412) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 126452293746728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577519767) (lf 8486421118188385828936) (lf 16577519767) (lf 16577519767)) (node (lf 3187075) (lf 855758702970912776) (lf 3187075) (lf 3187075))) (node (node (lf 221197) (lf 1035940071326973963) (lf 221197) (lf 221197)) (node (lf 8338874188302428700867) (lf 116553870131252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913288357932668928030) (lf 1117012562812010586) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309873) (lf 855760900920426508) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 828753601907441700) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8412553050711841521688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 918844280247222326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738633) (lf 134702523777060) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 123151745089547) (lf 1071961177267748926) (lf 647199)) (node (lf 4228243499) (lf 136347495350312) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 8486511182484352008250) (lf 14027448525) (lf 14027448525)) (node (lf 958517) (lf 6493920521460625080328) (lf 958517) (lf 958517))) (node (node (lf 116558232961156) (lf 102263910039610) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 1008900880973873196) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 1008916276150272072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 1071931485487562760) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 109955995140148) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1103473177297993736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 693635712381304852) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3408249) (lf 7010555472807673069606) (lf 319495)) (node (lf 1400875) (lf 900803496814116888) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1026937269984591926) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 134702523875376) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 918828891312324652) (lf 122058139566174) (lf 1695919)) (node (lf 1450033) (lf 125351036977192) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 109959619084352) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 7305604282303086018568) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48929945346069) (lf 116553870213127) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956091) (lf 7822320301741961707564) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 8412724216084984234060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 666609717644263436) (lf 3244315) (lf 3244315))) (node (node (lf 794689) (lf 1117018059967332363) (lf 794689) (lf 794689)) (node (lf 1630279) (lf 109959619084340) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 747674512212148236) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 855765298966937620) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 7305793441184017317910) (lf 155659)) (node (lf 55528894275619) (lf 7822194189957278826520) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874311) (lf 1035951066443415604) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099004218327990436) (lf 1103478675661520916) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1138699) (lf 83571943604235) (lf 891813892698193962) (lf 1138699)) (node (lf 26941055082509) (lf 94561624227880) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 918836583665762362) (lf 5436465223) (lf 5436465223)) (node (lf 140753461969072) (lf 1103496271069052996) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1204243) (lf 116557561364532) (lf 107759119564868) (lf 1204243)) (node (lf 12550824083) (lf 116556688949288) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1117015860944044096) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 792708308187611144) (lf 2007229) (lf 2007229))) (node (node (lf 6107389979) (lf 1008916274136809483) (lf 6107389979) (lf 6107389979)) (node (lf 5033746499) (lf 9150593961442522431532) (lf 5033746499) (lf 5033746499)) (node (lf 15101305051) (lf 1026937271729553492) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 792710506137124876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3408225) (lf 936849887898239002) (lf 1335435)) (node (lf 125355869642884) (lf 900803493190090776) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1035930175722176566) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846534) (lf 1103489670912180246) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774698310208405636) (lf 9060122664) (lf 7305793455477668479024) (lf 774698310208405636)) (node (lf 103915460010125) (lf 125351036878888) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 9150503897146556252218) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 5460866824533992112136) (lf 2007219) (lf 2007219))) (node (node (lf 3556941843) (lf 9060220982) (lf 3556941843) (lf 3556941843)) (node (lf 2031801) (lf 900814488306352172) (lf 2031801) (lf 2031801)) (node (lf 135254024700054) (lf 8412670170690432434248) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293443) (lf 882780299661443080) (lf 3293443) (lf 3293443))) (node (node (lf 761877) (lf 1008922871206674443) (lf 761877) (lf 761877)) (node (lf 55531042054213) (lf 126450682740788) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321423) (lf 9150621011627589025888) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 7674737324360576057356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 7305703376888051138596) (lf 10000343173)) (node (lf 26940786663461) (lf 918817891968090136) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698520779) (lf 1026930672914726966) (lf 14698520779) (lf 14698520779)) (node (lf 13282128667113555558440) (lf 1103492970386636836) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187975) (lf 126452897726504) (lf 107764488273988) (lf 1187975)) (node (lf 7449600047) (lf 954865381221548072) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 9150611983537613340730) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 7674512142180183867400) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 1008908577555300359) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 837764092986343468) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987383320) (lf 9150620998433449492552) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 123151745286196) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709958095056) (lf 1103489669972656136) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408193) (lf 747678907909849108) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3539321) (lf 882806693175001126) (lf 1368199)) (node (lf 10994520702000933650442) (lf 918817895323631640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114897932) (lf 1008926169741606966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 1103503966308384816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 139277) (lf 1026915282369413164) (lf 7453376422963449479230) (lf 139277)) (node (lf 35737416572945) (lf 918844280247222312) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 1026932871938015296) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477940) (lf 6493992579054663139336) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677893641) (lf 123154362794048) (lf 1677893641) (lf 1677893641)) (node (lf 34638576148527) (lf 9150485875051465343020) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867210) (lf 8486529206778466173004) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 7305586270103599759372) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 1117019159478976523) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1026932871938015284) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 855760903269236748) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7674755343157132083220) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 82470352125974) (lf 548883)) (node (lf 55528894308389) (lf 83567179104280) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259986953) (lf 1117018059967332404) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 1103489670777962516) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 900803497418096664) (lf 855777394668585002) (lf 614411)) (node (lf 11068532859376786292748) (lf 1008900880973791272) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 1026922976333267002) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1103512763743715396) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 123151745187851) (lf 936857581124190278) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1026943867054456872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003002017000365523092) (lf 125352782102592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 936849886690279432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 1117002668079775816) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 1026915281496997932) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 8412724223781565628506) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 891813890684928012) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7305793443383040573466) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 1116976278525100056) (lf 56628003282983) (lf 56628003282983)) (node (lf 936859236700815496) (lf 112155286831158) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720617126) (lf 134702523695130) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918828891447050372) (lf 102263909990440) (lf 891809490222497840) (lf 918828891447050372)) (node (lf 846771849111306380) (lf 102258474139688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 8412670162993851039802) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 6493884492663606050824) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 112155286749195) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1035922479140732972) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 8265123239698251857992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 891787499989942280) (lf 3547567) (lf 3547567))) (node (node (lf 253979) (lf 1026937272601968724) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 900822184887795764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008928926708908190) (lf 1035953267077333092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 909804096448970764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 101166076461092) (lf 11074117765)) (node (lf 57727649128487) (lf 1026904284635594776) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 954875276826345526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040681643) (lf 134701181108260) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302667) (lf 136348770959400) (lf 108864000032838) (lf 1302667)) (node (lf 16040468655) (lf 1035930175722176552) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 1116994970625966138) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 5682272789415183171592) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421443301523) (lf 1035930175722176523) (lf 87421443301523) (lf 87421443301523)) (node (lf 855787295844221082) (lf 900814488306450476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 8412670172889455689804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552459926) (lf 1035951066443415563) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840311429) (lf 8456241204) (lf 125907840311429) (lf 125907840311429)) (node (lf 140752589652176) (lf 134699302060040) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178821) (lf 792714904183635988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 101166210547750) (lf 79790579942186610048679940)) (node (lf 11611234467) (lf 8486457120597125791768) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 119855223881782) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 134703463465030) (lf 1958119) (lf 1958119))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 936853182003937342) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1035937872303685672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 981901273039798336) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 6494001586253917896712) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 125353654517824) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251522628260181950494) (lf 8486421102795223040044) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 1035940072937799756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 7305604284502109274124) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 136347898544139) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 981901273039798324) (lf 13490512067) (lf 13490512067)) (node (lf 59930430971973) (lf 891789700288266252) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490125) (lf 828747003898052630) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 828753601236353050) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 981868287690702872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 136347898544180) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1103496267847827476) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 1008889885857349639) (lf 936842187961401386) (lf 1663115)) (node (lf 103915728511147) (lf 94566456066088) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 7527172404258653405242) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 1103496271471706186) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 126450682724363) (lf 1071965570348154950) (lf 10403111059)) (node (lf 34638307581975) (lf 1035953265466703912) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161600663) (lf 7822338331533634011208) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544365527102) (lf 7231979435594699227144) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981886983952621706) (lf 954875276826345483) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161600707) (lf 102258474139700) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701855) (lf 9150612001129799385178) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 999900281742016524) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 891797395594592282) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 7527109335172172431384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 125351036977206) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 84670247796762) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253963) (lf 116557561364520) (lf 936853188446388286) (lf 253963)) (node (lf 3288719399) (lf 116553870131240) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 8265123232001670463546) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 630578721601978376) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 125351036895243) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 94562295398444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865689) (lf 981894678385999944) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 936823495189987336) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1026922976333217844) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338137) (lf 1103458883646619656) (lf 6510338137) (lf 6510338137)) (node (lf 3359035) (lf 828744804740546580) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 891802893152731172) (lf 13221798021)) (node (lf 57727112224777) (lf 7822320290746845429784) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 1035940071326974006) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973564586) (lf 134701315194918) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433735) (lf 94561624227851) (lf 114361558171728) (lf 1433735)) (node (lf 12819226791) (lf 112155286831144) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 1008916274136809536) (lf 15101206673) (lf 15101206673)) (node (lf 2040055) (lf 7305586267904576503816) (lf 2040055) (lf 2040055))) (node (node (lf 711652314142883974) (lf 109955995140103) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685107373) (lf 1035922479140831276) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 8412697194487219961932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 532505) (lf 123154363039840) (lf 532505) (lf 532505)) (node (lf 8412634141899923931268) (lf 1008916274136809524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1103466580496564236) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 936849887495585812) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014209030) (lf 3506557) (lf 855775195645329446) (lf 79791760605869320014209030)) (node (lf 12550758563) (lf 981868290106933272) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 123153758814262) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 16443179112) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 9060220980) (lf 7453376426261984362564) (lf 5436219409)) (node (lf 1466419) (lf 1008918473160097832) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1117009263874179136) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007709) (lf 747672310840082440) (lf 1007709) (lf 1007709))) (node (node (lf 84122707067016) (lf 136347495432203) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015844126878) (lf 8412670155297269645356) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241869901) (lf 9150566961834990714964) (lf 6241869901) (lf 6241869901)) (node (lf 3326241) (lf 6494001588452941152268) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 900803493189976088) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1117009263874179124) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280644) (lf 76974069055500) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260753) (lf 828753600967917590) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 7305766419586253045782) (lf 155653)) (node (lf 8338730055520019054755) (lf 1116976278524985368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1117012562409111604) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909316706469) (lf 1103466581033435156) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900799099506311300) (lf 3441023) (lf 91266445148198) (lf 900799099506311300)) (node (lf 59926672416811) (lf 9150611964845915668504) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280989720716) (lf 126452293746742) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17181819088) (lf 1103503967247908926) (lf 17181819088) (lf 17181819088))) (node (node (lf 14026940553) (lf 112155286732811) (lf 936856480538820676) (lf 14026940553)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 119855223881792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 7010555456314998652936) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 918844280247222279) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 981879285223211052) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1008922873220038740) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 747674510937079820) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3277151) (lf 792718202718519322) (lf 1335431)) (node (lf 1026915284114751620) (lf 83571339853848) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 981886979388424246) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 1103472078725873686) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112709673787525) (lf 83571944439832) (lf 7305766433879904206896) (lf 112709673787525)) (node (lf 103915728511141) (lf 116553870114856) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 900822188511789114) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 16442523736) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 8456142859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 136347898544168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104774) (lf 9150503904843137646664) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195139) (lf 8781505937789120135176) (lf 3195139) (lf 3195139))) (node (node (lf 761883) (lf 1117004865827602443) (lf 761883) (lf 761883)) (node (lf 1613893) (lf 119852807667764) (lf 1613893) (lf 1613893)) (node (lf 12913288357382577569822) (lf 8486529217773582450784) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326257) (lf 855760901994168332) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 7305658340891777351716) (lf 4630683653)) (node (lf 126455045701766) (lf 9150422813661565763608) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 954873077803057206) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738601) (lf 1103486373316771876) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 125353386082344) (lf 891820490707484740) (lf 647215)) (node (lf 7449468971) (lf 8456159272) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 9150593969139103825978) (lf 14027448521) (lf 14027448521)) (node (lf 2040053) (lf 828743704423596040) (lf 2040053) (lf 2040053))) (node (node (lf 116558434312324) (lf 918836583665713163) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399648923) (lf 1026915279751790636) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691792317210304249880) (lf 8486529204579442917448) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 1071931485487693832) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 1117012562409111563) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 112155286831156) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212113) (lf 1103478674856214536) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244351) (lf 738671708655091732) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3424633) (lf 7305703377987562766374) (lf 581639)) (node (lf 90067113590792198824411146) (lf 7822338305145354944536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 1035944469373550646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 1103486374122078256) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581133446) (lf 954857684640038923) (lf 130854232637544) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 126450682822696) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 954875276826345536) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 693629115311538184) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1677910025) (lf 116553870213131) (lf 1677910025) (lf 1677910025)) (node (lf 35738356211759) (lf 8265042159511796252716) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 8486511192379956658252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 8781316788803793485836) (lf 3277083) (lf 3277083))) (node (node (lf 6510092313) (lf 1117018061242564708) (lf 6510092313) (lf 6510092313)) (node (lf 56630151028807) (lf 954875276826345524) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 765688910721662988) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 882786896731209748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 7674737329858134196246) (lf 286731)) (node (lf 29140078370853) (lf 8264916047727113371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 1117015860944044084) (lf 44535120453641) (lf 44535120453641)) (node (lf 134155788124324) (lf 134702523645972) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 106507) (lf 83571943833624) (lf 101166478983210) (lf 106507)) (node (lf 59926672416781) (lf 94562295316520) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 954865381221597242) (lf 6376005711) (lf 6376005711)) (node (lf 17181573296) (lf 134703328460868) (lf 17181573296) (lf 17181573296))) (node (node (lf 1543675923) (lf 119852807651339) (lf 909835983359918150) (lf 1543675923)) (node (lf 102266595197074) (lf 1008926169741606952) (lf 102266595197074) (lf 102266595197074)) (node (lf 1098999269653364932) (lf 123153758814272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 855785093397463048) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 1035937872303685643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 1008900882987483180) (lf 5570617411) (lf 5570617411)) (node (lf 14832853205) (lf 9150621005030519259220) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 792710507210866700) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3440993) (lf 101165405241370) (lf 1335443)) (node (lf 1368103) (lf 954846689523843096) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 1116994970222805046) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720846502) (lf 134700241453078) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918813498284261508) (lf 3489988619) (lf 7453376415266868084784) (lf 918813498284261508)) (node (lf 846773498580123812) (lf 126450682724392) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 918836587021303866) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 5534653800828964536328) (lf 2023651) (lf 2023651))) (node (node (lf 5704425491) (lf 4295409675) (lf 5704425491) (lf 5704425491)) (node (lf 16644513944) (lf 918828887084269612) (lf 16644513944) (lf 16644513944)) (node (lf 135254830006422) (lf 8486457146985404858440) (lf 135254830006422) (lf 135254830006422)) (node (lf 3318163) (lf 882780300735184904) (lf 3318163) (lf 3318163))) (node (node (lf 761869) (lf 1008922874092453972) (lf 761869) (lf 761869)) (node (lf 55531042086981) (lf 136347495350324) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 1035951068054077536) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 891789697939456012) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 792723701350400036) (lf 11074084997)) (node (lf 22542605918217) (lf 954846689523925016) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198019) (lf 1035937872303685686) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757233557544) (lf 1103496268921569316) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1302673) (lf 126450682626059) (lf 936857586492899398) (lf 1302673)) (node (lf 11879702699) (lf 981886979388424232) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1026922978078392378) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 666607517547266056) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 1008908577555300363) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 8264979109117012951084) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 1035937873914544200) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 1026943869671735392) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 125351036977204) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589668572) (lf 1103490769484300296) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440961) (lf 747678908983590932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3187075) (lf 891813892429758502) (lf 1630343)) (node (lf 102816082665643) (lf 8043735262827291246616) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 1026940568519524406) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493358686254) (lf 134701986414640) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 1035922481355735084) (lf 7674737351848366751806) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 954873077803057192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 1035940071326974016) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 828752500516749320) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5972893717) (lf 123151745286155) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 900814491930394668) (lf 69823216705591) (lf 69823216705591)) (node (lf 999920078253867162) (lf 9150611993433217990732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 675616915825278988) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 1117019160754192486) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 1035940071326974004) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930430972003) (lf 1103489670241091596) (lf 59930430972003) (lf 59930430972003)) (node (lf 3375437) (lf 909808494495481876) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 828752501724708890) (lf 548899)) (node (lf 55528894341157) (lf 900803493190074392) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 125352782102580) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 882786899080019988) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 918817895927611416) (lf 7453376411968333201450) (lf 1155211)) (node (lf 11068532857727317475340) (lf 1026915279751708712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 1035930175722225722) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1103496271203270726) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 125353386082356) (lf 999907975236354118) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1035951066443415592) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269653250196) (lf 1117019159478976576) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544902529118) (lf 101164197281800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 109959619084295) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 9150620983040286703660) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 8486511200076538052698) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 909828289194442764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7453376403172240179226) (lf 1089541)) (node (lf 56628540153895) (lf 83571339870232) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514207752328) (lf 116553870213174) (lf 110514207752328) (lf 110514207752328)) (node (lf 9076870067985174806694) (lf 855768599447978010) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 112155286634507) (lf 936845486496284720) (lf 253969)) (node (lf 846773498580074636) (lf 4295409704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553310987325458780586000) (lf 8486457139288823463994) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 828739306377019400) (lf 1859763) (lf 1859763))) (node (node (lf 5704687637) (lf 116553870131211) (lf 5704687637) (lf 5704687637)) (node (lf 34638576115739) (lf 1116987273641361452) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 8412697192288196706376) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707))) (node (node (lf 253975) (lf 1035944471588290644) (lf 253975) (lf 253975)) (node (lf 97926681115943860034904068) (lf 918836583665713204) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 1117018060370149476) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 936825695286984716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 855774096133701668) (lf 13221601413)) (node (lf 57727112241161) (lf 1116976278525181976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 981896874993221686) (lf 1679437) (lf 1679437)) (node (lf 15235375275) (lf 1103512761596231716) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433739) (lf 8456044555) (lf 1071965575314260038) (lf 1433739)) (node (lf 11745452199) (lf 1116994970222805032) (lf 11745452199) (lf 11745452199)) (node (lf 15101206729) (lf 918844280247222336) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 828744803935240200) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 1116994970222804999) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844155546) (lf 954857684640202796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961290) (lf 9150539935839179931724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 253977) (lf 1117015861950873696) (lf 253977) (lf 253977)) (node (lf 125908377182341) (lf 918844280247222324) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 666609718516678668) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 792714905257377812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 999900283486847014) (lf 79791760533807327459983364)) (node (lf 12550774955) (lf 9150539907251877609496) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 1026943867054456886) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 134703731900490) (lf 1958095) (lf 1958095))) (node (node (lf 5435957257) (lf 3624304651) (lf 936853183077679166) (lf 5435957257)) (node (lf 11879702701) (lf 1117002666804314152) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1008922871206674496) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 828753600028393480) (lf 1007707) (lf 1007707))) (node (node (lf 101715094462601) (lf 126450682822667) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015844126878) (lf 9150503889449974857772) (lf 105015844126878) (lf 105015844126878)) (node (lf 1810525) (lf 1117004866230616140) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 7453178237092054122508) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 774702701744554008) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 1008922871206674484) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971941) (lf 1103492968776024076) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178833) (lf 7010456384819777716246) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 7305658335394219212826) (lf 1204357)) (node (lf 125905692565667) (lf 1008889885857579032) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 102258876825654) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 134700107235348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 1008889888475185176) (lf 855785096081817648) (lf 1155085)) (node (lf 97318390292621) (lf 3624304680) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 7822320309438543102010) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 134703731245130) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 136347495333895) (lf 111057654448202) (lf 12013723795)) (node (lf 65425170161687) (lf 1117018059967332392) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577716423) (lf 8043699260418551283784) (lf 16577716423) (lf 16577716423)) (node (lf 2105593) (lf 7305766411889671651336) (lf 2105593) (lf 2105593))) (node (node (lf 981886983751221386) (lf 1026932871938015243) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235342531) (lf 4295409716) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451407) (lf 1026940570264436826) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 101164465848332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 909811793030365210) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 7822257240352062128152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 126450682822710) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755017) (lf 134700510019610) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 119852807553035) (lf 104465953390654) (lf 385035)) (node (lf 4228259887) (lf 123151745204264) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632368042000) (lf 8486484160886587736122) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 991349) (lf 5534689829625983565832) (lf 991349) (lf 991349))) (node (node (lf 954846693886673028) (lf 136348502523958) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 918828887084285996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769417) (lf 8412724213885960978504) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 936823496263729160) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1035930175722176564) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338129) (lf 1103463281693196296) (lf 6510338129) (lf 6510338129)) (node (lf 3391803) (lf 675621313871790100) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3424627) (lf 90166933520420) (lf 1105927)) (node (lf 57727649128457) (lf 8265042148516679974936) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 1117004865827602486) (lf 42336231399437) (lf 42336231399437)) (node (lf 15168258218) (lf 134701315325990) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695879) (lf 837764092583575563) (lf 1071971072872398928) (lf 1695879)) (node (lf 16040452263) (lf 116553870213160) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 1026930672914726976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 7674521149379438624776) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 109955995140107) (lf 1253401) (lf 1253401)) (node (lf 12685099180) (lf 1116987273641459756) (lf 12685099180) (lf 12685099180)) (node (lf 122610379350219) (lf 8486484170782192386124) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463))) (node (node (lf 794649) (lf 1035953267681312868) (lf 794649) (lf 794649)) (node (lf 8412670170696942895236) (lf 1026930672914726964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 693631316683603980) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 101165002588180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 84122371432581) (lf 3539325) (lf 7305793449980110340134) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 8412724187497681911832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769924) (lf 1035953265466703926) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17248936145) (lf 12349038696) (lf 17248936145) (lf 17248936145))) (node (node (lf 9731940489) (lf 4295393291) (lf 891820484265033796) (lf 9731940489)) (node (lf 3691421747) (lf 1026932871938015272) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 116556688949312) (lf 51133264076821) (lf 51133264076821)) (node (lf 958573) (lf 747672311913824264) (lf 958573) (lf 958573))) (node (node (lf 101165338640532) (lf 136348770959424) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819218590) (lf 9150539918246993887276) (lf 12819218590) (lf 12819218590)) (node (lf 761947) (lf 981901275455766612) (lf 761947) (lf 761947)) (node (lf 3195173) (lf 828753600296828940) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 918817891967893528) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 116556688949300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1103503963892465676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293521) (lf 7010510428015306260502) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 855766398478565398) (lf 286725)) (node (lf 1351717) (lf 83571339755544) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 119855223881780) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788370116) (lf 1103472078591655956) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 900803497552822404) (lf 3506559) (lf 7305703380186586021930) (lf 900803497552822404)) (node (lf 24741897609229) (lf 9150620972045170425880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 136347898544182) (lf 1695823) (lf 1695823)) (node (lf 17181819056) (lf 134702925938750) (lf 17181819056) (lf 17181819056))) (node (node (lf 14027202705) (lf 116557292929076) (lf 936856481612562500) (lf 14027202705)) (node (lf 3691405331) (lf 1035944469373550632) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400518164) (lf 1026943867054456896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105533) (lf 7305703361494888349704) (lf 2105533) (lf 2105533))) (node (node (lf 3959676955) (lf 918844280247222283) (lf 3959676955) (lf 3959676955)) (node (lf 4765294659) (lf 8412724198492798189612) (lf 4765294659) (lf 4765294659)) (node (lf 761941) (lf 8486529211176512684116) (lf 761941) (lf 761941)) (node (lf 3309863) (lf 765688908372852748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3318163) (lf 855785094605422618) (lf 1597575)) (node (lf 125355399856260) (lf 837753097467379736) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 1008908577555300406) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143297191) (lf 1103478675795738646) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 94560953106443) (lf 855780693203468336) (lf 112711552868493)) (node (lf 97318390243469) (lf 119852807651368) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7822338323837052616762) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 134705073422430) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 102258474139659) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 94561624293420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122059885166742) (lf 918844283602698312) (lf 122059885166742) (lf 122059885166742)) (node (lf 3252619) (lf 7305793433487435923464) (lf 3252619) (lf 3252619))) (node (node (lf 6241345557) (lf 1117004867103031372) (lf 6241345557) (lf 6241345557)) (node (lf 46734412161093) (lf 123151745204276) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321435) (lf 9150612004428334268512) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 7305793435686459179020) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 747687705076613156) (lf 4630814725)) (node (lf 126455515504774) (lf 837753102030815256) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410282221763) (lf 981894675969933366) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731139051561) (lf 1103489671851704356) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 81605370723245044590002182) (lf 125351036780555) (lf 909834889216999492) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 102258876825640) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1008908579568877626) (lf 15101206735) (lf 15101206735)) (node (lf 2007269) (lf 7231790284410349322248) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 954865381221548043) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1116987273641377836) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987481624) (lf 9150611991234194735176) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1026943867054456839) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 116553870213172) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 134702523547656) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 6494001592850987663380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3449251) (lf 792724800862027814) (lf 1122439)) (node (lf 10994466657705893576714) (lf 8265060162915189489688) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344237589254090412032012) (lf 1117009263874179126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1103489672657010736) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 981879282806915083) (lf 7305793463174249873470) (lf 1187857)) (node (lf 35737416622121) (lf 136347495432232) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 981896874993221696) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 693629116385280008) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972893719) (lf 116557561364544) (lf 5972893719) (lf 5972893719)) (node (lf 69823350956087) (lf 8412616112101741101100) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 9150593979034708475980) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 6493929530858903093260) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207314849808) (lf 125352782102539) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12027628456416746422278) (lf 981896874993221684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859779) (lf 134702523580428) (lf 1859779) (lf 1859779)) (node (lf 3162443) (lf 891794095985967124) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 891795195497594902) (lf 548875)) (node (lf 55528357437477) (lf 9150359763266782461976) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 123153758814260) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 101165002874900) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 83572212269080) (lf 999900283755282474) (lf 221195)) (node (lf 11068262641749675245580) (lf 918828887084204072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 981886979388473402) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 1103503967650562116) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 123151745187847) (lf 936857580050448454) (lf 5570207763)) (node (lf 29140480991253) (lf 1117012562409111592) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 1035953265466703936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753864720572) (lf 882806691161735176) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 102815008776339) (lf 1117002666804314119) (lf 102815008776339) (lf 102815008776339)) (node (lf 6644359235) (lf 8486529189186280128556) (lf 6644359235) (lf 6644359235)) (node (lf 14832853197) (lf 1035944470984310868) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 855785093665898508) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3473761) (lf 101165405372442) (lf 1597587)) (node (lf 30239321546787) (lf 1008889885857595416) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455598217) (lf 102263037575222) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071983720075411622) (lf 134700241584150) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 3624206347) (lf 7674737344151785357360) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 136347495333928) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 8043735281518988918842) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 5682227753418909384712) (lf 2023635) (lf 2023635))) (node (node (lf 3556974613) (lf 9328656438) (lf 3556974613) (lf 3556974613)) (node (lf 16644513944) (lf 1008900880973856812) (lf 16644513944) (lf 16644513944)) (node (lf 1108007568218308758) (lf 9150539933640156676168) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3350935) (lf 7674737322161552801800) (lf 3350935) (lf 3350935))) (node (node (lf 1279072873453092876) (lf 1026937272333533268) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926090784102505085681668) (lf 8456159284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 1117015861346893920) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 891789699013197836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3260783) (lf 855785095276511268) (lf 13221568645)) (node (lf 57727112241189) (lf 981868287690801176) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537163) (lf 1117002666804314166) (lf 14698537163) (lf 14698537163)) (node (lf 16040878283) (lf 134701180977188) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433745) (lf 126453166161960) (lf 108863999901766) (lf 1433745)) (node (lf 11879702695) (lf 1008908577555300392) (lf 11879702695) (lf 11879702695)) (node (lf 15101206733) (lf 9150620990736868098106) (lf 15101206733) (lf 15101206733)) (node (lf 8121147495) (lf 8191020976244990836744) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 1008908580441292858) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 9150422824656682041388) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1117002667207360584) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 1035951066443415559) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 126450682822708) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 1103496267042521096) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 765693306419363860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3219847) (lf 909828290939273254) (lf 1122313)) (node (lf 11745468587) (lf 8265096191712208519192) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1035947767908483126) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 134702926594110) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5435957261) (lf 1035922479140667403) (lf 891817185730150462) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1008916274136809512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 1117004865827602496) (lf 1794259) (lf 1794259)) (node (lf 136905708437688) (lf 738665111585325064) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972893705) (lf 125353386082368) (lf 5972893705) (lf 5972893705)) (node (lf 69823216672815) (lf 7822338316140471222316) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253801626) (lf 1026932873683042380) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473693) (lf 828747003226963980) (lf 3473693) (lf 3473693))) (node (node (lf 2886000675) (lf 126452293746699) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1117004865827602484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930162520133) (lf 882782501033508876) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391821) (lf 81370840498196) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7305649328194964455450) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 918817891967991832) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874309) (lf 1117019159478976564) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 1103490770289606676) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 954846692946640920) (lf 7674737340853250474026) (lf 1269899)) (node (lf 11068532859376786243596) (lf 1035922479140667432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 1116994970222854202) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 134703462678598) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 125351036878859) (lf 108858631192646) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1117015860944044072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 126452293746752) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529086) (lf 999900281473581064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402512576650) (lf 109959619084299) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235326147) (lf 1035922480751755308) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 936849886958714892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3424613) (lf 7674737332057157451802) (lf 872488965)) (node (lf 56628540203047) (lf 837753097870065688) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362699792520) (lf 119852807749686) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500755045) (lf 1103489671180615706) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 116557292929064) (lf 96764003287088) (lf 385041)) (node (lf 1433647) (lf 109955995058216) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 9150539925943575281722) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7305541231908302716936) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 119852807667723) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 94566456131628) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 8486484168583169130568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 909801897425715208) (lf 3178761) (lf 3178761))) (node (node (lf 516127) (lf 1035944469373550603) (lf 516127) (lf 516127)) (node (lf 112713432342723) (lf 954865381221548084) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338141) (lf 1117019159881777254) (lf 6510338141) (lf 6510338141)) (node (lf 3424567) (lf 76972793987084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 7674737337554715590692) (lf 11074183301)) (node (lf 26940786647049) (lf 83571339952152) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 1008918473160097846) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973761226) (lf 1103478676869480486) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695883) (lf 94561490010123) (lf 936859785516154954) (lf 1695883)) (node (lf 12819226795) (lf 102263037575208) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 954873077803057216) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 7010438362724686807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 1116994970222805003) (lf 10671562903) (lf 10671562903)) (node (lf 846779546229620890) (lf 981879282807078956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357961242) (lf 954875279644983372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 532511) (lf 1117015860944044043) (lf 532511) (lf 532511)) (node (lf 8412670172896167502018) (lf 954873077803057204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 855785094202769428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 101166210678822) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 954846692342661144) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1035951066443415606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 134704134553680) (lf 1958063) (lf 1958063))) (node (node (lf 401425) (lf 102258474123275) (lf 104460584681534) (lf 401425)) (node (lf 11879686289) (lf 109959619084328) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1026937269984591936) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7010510420318724866056) (lf 1007675) (lf 1007675))) (node (node (lf 101715094446217) (lf 136347495432199) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819316910) (lf 918828890439909420) (lf 12819316910) (lf 12819316910)) (node (lf 6510321755) (lf 8265123246295321624660) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 693631314334793740) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 83566507917336) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1026937269984591924) (lf 15503794375) (lf 15503794375)) (node (lf 57731139018789) (lf 1103496267310956556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 7305604289999667413014) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 747682206444732442) (lf 1335429)) (node (lf 125905692565637) (lf 1026904284635496472) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 900822184887795766) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 1103503964429336596) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5167751181) (lf 1026904286984699928) (lf 891813893100847152) (lf 5167751181)) (node (lf 103915460059301) (lf 4295393320) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 8265042167208377647162) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 1103503968455868496) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 136348502523956) (lf 114356189331536) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 125352782102568) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14966907031) (lf 8265060189303468556360) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 7674701293364533772296) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 1026932874555457612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 109955995058228) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451359) (lf 9150621008329054142554) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 7305766414088694906892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 84669375381530) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8043618169236979400728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 136347495432246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 1103473179177041956) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647179) (lf 123151745089543) (lf 999903583229689918) (lf 647179)) (node (lf 7449485359) (lf 125351036895272) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 981886981804605498) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 5682263782215928414216) (lf 958565) (lf 958565))) (node (node (lf 116558434312338) (lf 9329164342) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104749883086422042) (lf 954857684640120876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287234073) (lf 8486511190180933402696) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 999873890375893000) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 1008926169741606919) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1116994970222805044) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321753) (lf 1103464381204840456) (lf 6510321753) (lf 6510321753)) (node (lf 3440955) (lf 828747003763834900) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3252619) (lf 828755801064947750) (lf 73735)) (node (lf 10920940888539839889416) (lf 8486403077401597247512) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928551710733) (lf 112158642372662) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857051963562) (lf 134702523826218) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433759) (lf 837764098019508268) (lf 12348883032) (lf 1433759)) (node (lf 16040583343) (lf 119852807749672) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1035937872303685696) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 675614716802023432) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 109960491499584) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 94566456229932) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 9150566957436944203852) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 666609716570521612) (lf 3326231) (lf 3326231))) (node (node (lf 532497) (lf 1035953265466703883) (lf 532497) (lf 532497)) (node (lf 8412670172895966150788) (lf 1035937872303685684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1103472078054785036) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 999900282278887444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 7674737338654227218470) (lf 110511187435657)) (node (lf 1417261) (lf 9150593950447406153752) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1117018059967332406) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248936113) (lf 1103489673596534846) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456909) (lf 109955995041799) (lf 8191246189211708604484) (lf 11879456909)) (node (lf 3959857203) (lf 1035940071326973992) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1008926169741606976) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 8781397851398063046664) (lf 893021) (lf 893021))) (node (node (lf 828746454143238280) (lf 9060728896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015844126878) (lf 954857687458938924) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321749) (lf 8412724220483030745172) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 7010510422517748121612) (lf 3162407) (lf 3162407))) (node (node (lf 15235080355) (lf 954846689523728408) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1008926169741606964) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 999876091345354764) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342673) (lf 828755799991205910) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 8781505945485701529622) (lf 548869)) (node (lf 29139809902627) (lf 7379472332187444281368) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852103) (lf 1026943867054456884) (lf 48933703852103) (lf 48933703852103)) (node (lf 134155788370084) (lf 738671711003901972) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 900803498022609030) (lf 3539327) (lf 855785095679164458) (lf 900803498022609030)) (node (lf 59926403964965) (lf 1116976278928293912) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 900822184887844922) (lf 5436465227) (lf 5436465227)) (node (lf 15973613744) (lf 1103490773510832196) (lf 15973613744) (lf 15973613744))) (node (node (lf 936845489248239752) (lf 116553870114827) (lf 999906875724726340) (lf 936845489248239752)) (node (lf 12550824099) (lf 1117009263874179112) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1035951066443415616) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 792708307113869320) (lf 2007261) (lf 2007261))) (node (node (lf 3959644179) (lf 1008916274136809479) (lf 3959644179) (lf 3959644179)) (node (lf 5033730115) (lf 8486511174787770613804) (lf 5033730115) (lf 5033730115)) (node (lf 761933) (lf 9150611997831264501844) (lf 761933) (lf 761933)) (node (lf 3326247) (lf 7305703363693911605260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3342687) (lf 882806692369694746) (lf 1204363)) (node (lf 1026915284114751620) (lf 83567179120664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 1026922976333217846) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 134702523662358) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 3489988615) (lf 8781505959779352690736) (lf 112711552835717)) (node (lf 103915728511117) (lf 123151745187880) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 8265060181606887161914) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 134706147213416) (lf 2007251) (lf 2007251))) (node (node (lf 1677893651) (lf 102263909990454) (lf 1677893651) (lf 1677893651)) (node (lf 1515672) (lf 94562295382060) (lf 1515672) (lf 1515672)) (node (lf 135254830104726) (lf 8265096218100487585864) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675))) (node (node (lf 172045) (lf 1008922873824018516) (lf 172045) (lf 172045)) (node (lf 55530505183301) (lf 125351036895284) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195727) (lf 1026943868799320160) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 7453376395475658784780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 828759099465662500) (lf 9463472261)) (node (lf 1035923583015338118) (lf 900803493190172696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 1008916274136809526) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 1103490771363348516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187979) (lf 125353654517800) (lf 936856486981271620) (lf 1187979)) (node (lf 7449468967) (lf 918836583665713192) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 8486529196882861523002) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 7305577260705321746440) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 981886979388424203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 94566456148012) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601361141784) (lf 1026930674659786824) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 119852807749684) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 1103486371437723656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3506553) (lf 855785095410728998) (lf 1237127)) (node (lf 10994520702001000833034) (lf 9150503878454858579992) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 100344827939107644646129676) (lf 116556688949302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291535) (lf 134701986283568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 1026915279751708683) (lf 882809986475393086) (lf 1140957193)) (node (lf 35737416605737) (lf 8456241192) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1008918473160097856) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988130267224) (lf 6125057697579801018376) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48929945346057) (lf 123151745286151) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956063) (lf 8486403088396713525292) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 1008918475173527628) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 828744804203675660) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1117019160485757030) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1008918473160097844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 855760902866583564) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 891794097059708948) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3293529) (lf 891795196571336726) (lf 286739)) (node (lf 29139809902597) (lf 837753097467363352) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964745) (lf 1035953265466703924) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 1103486372243030036) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 83567178874887) (lf 101166479114282) (lf 352267)) (node (lf 11068532859376786292772) (lf 954857684640038952) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 1008908577555349562) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 134703328591940) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 123154362794036) (lf 8191291226307494019142) (lf 1812127763)) (node (lf 1387172460461703204) (lf 119855223881768) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098995421161226388) (lf 1117018059967332416) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975227999) (lf 891813890416492552) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 1117009264277127252) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 882806691430170636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3514795) (lf 855768597501820954) (lf 1597603)) (node (lf 30239724216359) (lf 1026904284635512856) (lf 30239724216359) (lf 30239724216359)) (node (lf 114362699792580) (lf 109955995140150) (lf 114362699792580) (lf 114362699792580)) (node (lf 1108012517094375590) (lf 1103472078994309146) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918828891648401546) (lf 102258474024971) (lf 891809489148756016) (lf 918828891648401546)) (node (lf 846773498580123788) (lf 8456142888) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 6124949611188743929864) (lf 2023603) (lf 2023603))) (node (node (lf 5704458261) (lf 112159246352438) (lf 5704458261) (lf 5704458261)) (node (lf 16644513944) (lf 1026915279751774252) (lf 16644513944) (lf 16644513944)) (node (lf 53332287332425) (lf 954873080621727816) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 891787498916200456) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1026937269984591883) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 102258876825652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 9150621013826612281444) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 8781541968785162420236) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 999900283352629284) (lf 10000375941)) (node (lf 26940786663433) (lf 1008889885857677336) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 109959619084342) (lf 14698504387) (lf 14698504387)) (node (lf 16040878251) (lf 1103503965503078436) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695889) (lf 136348502523944) (lf 999907981276201030) (lf 1695889)) (node (lf 12819243183) (lf 1026922976333217832) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 1035930177333149754) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 666607518621007880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 1026922976333217803) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 837764097147093036) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909905947) (lf 8265096220299510841420) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 6493920523659648335884) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 136347495432244) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589668560) (lf 134699301928968) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 828759098391920660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 936849888703545382) (lf 40134926082057)) (node (lf 102815948431523) (lf 8412670144302153367576) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 1117012562409111606) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584176538181550126) (lf 134703329247300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 139273) (lf 1116987273641295883) (lf 891817186803892286) (lf 139273)) (node (lf 11215908654132681342992) (lf 1026930672914726952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 112158642372672) (lf 1728707) (lf 1728707)) (node (lf 140754200461496) (lf 738665112659066888) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84122774184073) (lf 125351036977163) (lf 84122774184073) (lf 84122774184073)) (node (lf 96111964126363120197550110) (lf 8412634126500250615852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 9150621000632472748108) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490077) (lf 7010456379322219577356) (lf 3490077) (lf 3490077))) (node (node (lf 3422904355) (lf 136348502573176) (lf 3422904355) (lf 3422904355)) (node (lf 113812943986883) (lf 112158642372660) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930162520101) (lf 1103490769752735756) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457357) (lf 1071938082557460500) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 738675007189975066) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 954846689523826712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 126452293746740) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1103492969312894996) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 954846693215076376) (lf 891806191687614506) (lf 1400971)) (node (lf 97318390292645) (lf 1116987273641295912) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 102263037624378) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 134703462809670) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 125353654517812) (lf 1071965570348023878) (lf 14161191059)) (node (lf 34638307680279) (lf 123153758814248) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967005335) (lf 136347898544192) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902398014) (lf 101164197412872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 981871590588432522) (lf 109960491941960) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 1116987274044571692) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 1008926171754922074) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522861) (lf 101164465717260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 891797394520850458) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 7379535382582227583000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362699776136) (lf 123151745286198) (lf 114362699776136) (lf 114362699776136)) (node (lf 57731273498697) (lf 1103496268250480666) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 116553870016523) (lf 891817192172601406) (lf 647185)) (node (lf 3288719403) (lf 112155286749224) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 954865384040333370) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 630578720528236552) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108257235077) (lf 123154362794038) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909034) (lf 837764092583657516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48933972287513) (lf 9150566955237920948296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 909801898499457032) (lf 3211529) (lf 3211529))) (node (node (lf 778271) (lf 1117009264881107028) (lf 778271) (lf 778271)) (node (lf 117111478853827) (lf 1008908577555300404) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 134703328747588) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 1071933684510818316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 891802892078989348) (lf 13221666949)) (node (lf 57727649128485) (lf 7527172385566955733016) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 1026932871938015286) (lf 59928820162635) (lf 59928820162635)) (node (lf 15973761194) (lf 134702523793446) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302663) (lf 94567060127788) (lf 111063023288394) (lf 1302663)) (node (lf 16040452267) (lf 109955995140136) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 981894675969933376) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 102263910547514) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 1026915279751872556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 8265123241897275113548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 204817) (lf 1117015862219309152) (lf 204817) (lf 204817)) (node (lf 7822338331541218279556) (lf 981894675969933364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 666609718919331852) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 891813891221798932) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869319544422404) (lf 3473789) (lf 1071957877524906022) (lf 79791760605869319544422404)) (node (lf 12550791339) (lf 9150566928849641881624) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1117015860944044086) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 16443179096) (lf 16040911055) (lf 16040911055))) (node (node (lf 663569) (lf 102263909990452) (lf 1071961172301512766) (lf 663569)) (node (lf 97318457409680) (lf 954875276826345512) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 1035944469373550656) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 7305658325498614562824) (lf 1007725) (lf 1007725))) (node (node (lf 828746454143238280) (lf 136348502523968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819316894) (lf 8265096202707324796972) (lf 12819316894) (lf 12819316894)) (node (lf 6241869909) (lf 8412697198885266473044) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 738667310608580620) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 83567179005976) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1035944469373550644) (lf 15503777987) (lf 15503777987)) (node (lf 59930162274341) (lf 134699570364428) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244369) (lf 693636811892932630) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 7305676349792728727578) (lf 1597573)) (node (lf 94569074278532) (lf 1035911484024455192) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 918836583665713206) (lf 57730333810761) (lf 57730333810761)) (node (lf 127008828350631) (lf 134700107366420) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 1035911486239457304) (lf 101166881636400) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 109955995041832) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8412616119798322495546) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 134704133898320) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 136347495333899) (lf 130849266532440) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1117019159478976552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716375) (lf 8412634141893413404744) (lf 16577716375) (lf 16577716375)) (node (lf 2105569) (lf 855758701897170952) (lf 2105569) (lf 2105569))) (node (node (lf 221205) (lf 1035940073541779532) (lf 221205) (lf 221205)) (node (lf 15235375299) (lf 112155286749236) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 1035947769519194202) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260721) (lf 7674701295563557027852) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 6494001601647080685604) (lf 4630618117)) (node (lf 95668720124038) (lf 8264979098121896673304) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175202411205714526218) (lf 8456241206) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273269289) (lf 1103478676735262756) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385055) (lf 123154362794024) (lf 104465953521726) (lf 385055)) (node (lf 3154468903) (lf 126450682740776) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 8412724206189379584058) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 6124985639985762959368) (lf 958549) (lf 958549))) (node (node (lf 954846693886673028) (lf 102263641604154) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559963) (lf 981879282806997036) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 9150593976835685220424) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 74773770731528) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 102263037575220) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510288977) (lf 1103472077786349576) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 7010456383720266088468) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3375481) (lf 828759099599880230) (lf 188423)) (node (lf 10920940892388331913224) (lf 9150485864056349065240) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 1008922871206674486) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 101166479269930) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 94562295316491) (lf 130854232637528) (lf 1695903)) (node (lf 8781505959783715651750) (lf 123151745286184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1117002666804314176) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 675614717875765256) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13745439023113) (lf 112155286831115) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 7527172396562072010796) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 981896877409255500) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163))) (node (node (lf 794641) (lf 1035953267949748324) (lf 794641) (lf 794641)) (node (lf 8412670172896167501956) (lf 1117002666804314164) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892579) (lf 738667312957390860) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 101165002719252) (lf 3260743) (lf 3260743)))) (node (node (node (lf 684626317392527492) (lf 3383707) (lf 891803991590617126) (lf 684626317392527492)) (node (lf 26941055131685) (lf 1008889887871205400) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769868) (lf 125352782102582) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040730801) (lf 1103496270666399806) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 109955995041803) (lf 891820485338775620) (lf 14026940557)) (node (lf 3557187619) (lf 1117004865827602472) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632900) (lf 1026940568519524416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 765686709349597192) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165338640520) (lf 8456241163) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592305) (lf 8265123224305089069100) (lf 4362592305) (lf 4362592305)) (node (lf 6510321741) (lf 8486511196778003169364) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 7305658327697637818380) (lf 3211559) (lf 3211559))) (node (node (lf 12013887651) (lf 1008889885857480728) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1026940568519524404) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 134699570495500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 101165136805910) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p38905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e490ad21503c949f606780e105ed49ee18c91c8a4f30c648f65277806a027a3a7c0c50e9e2094428866ea4eb1ce43c7472b81e2123c3955273890e01741c4840b07cd49c607884950c261caa934d269018949be43587f3096949b607e868aa4d7017420583eaa4d31d2c39c80748ea31d4406245a38e22168a0a4c05d02c60522933c1110281499606580dd05ed498e2dd914ea4c31ce43fb472b84b61044392c05d0e490c6e39583ea862f0c6c18b9138a4bf1d1c0624229845208e242cc87310b21a8292ec3611561496e02e824b007201c292cc33506dd495e39c879ca4ab058c077824f05724722929c05d00761074039525186fe0bc28fcc5bb0971472602e91f9104a1e1411b800f000a47228fcc05d0e7a1d6c8fc51e9a3d208ea3e2c84f0f89474606291d103c91d863ab8760a3a7005406291d30e451e4641287908fab21743ea47e38f8e1f8a3a0c7410189493e0f9821e8e931d24062514f818a12e48a78746a49b0b44341524b8e721d12924c10f028d098e19a8262a36b01a48da5247811e098a91cc6bb247149161b08380a48722043ddc8730f7549063ab8774a47f03f415282f6a397024c07e82a523951ca64128728847f0b3411f523d8dc648ee37f886110e621c23c4c8550f1147de06580d723ed46d616691b4a4731b2c371481590e6205291bc6cf0dc60c7c1288380a46b1d5c3c7523385c248c6332868490c72194431522f8e9e0312916c4d30ba11ffe43987fea4571b0417e8310a4530bf4187437d838e0df2913c635226d4896181836b067121f643f887d23511ee635d82fd06721ee443f885f0dc5488e25080e2a44312b42d8472d81f61cb290fc1f1043d48463609210a43b019c0e58158a4230bf4908521b84ca486606291d30f191e2e435878aa42f21743c052158eea1ce642e8738a41301841279208a427017c0a451ed80be47b2908c30f232e0ce2907c87f0f714836360830f234e1b8a905c78d0f360bb2904c03700e11d0e4368742a40f46fc17651398d421bfc89c88568e2f1ccc38b51fd8d761ccc8d451f1811e01840f691fd04ca1dfc8f5c86d0f1947a68f887808efb01848fe47418e8e21ac3a0472d812647a2395c7e3018a1cb43a847218efa1e14390872b0e6a1f848f552058e960312392c0c50e8e1d2c39087250e6a1f748f5d1eb00e9480e42e87dca4031e1441287e0a3ff1e8417651fd83da08e28fdc38907d947e60388003028d1e6e436879aa3ef012403f51f58132126c07151f3a3e603128f7d1ef01891d5e42e8756a3e71d5c8f8c85d0e9547be3a6916f028d47b6062874b0e4a1d5c0a747a18e561e828f5c00707cd46ee04991ba8ea721ac3a951e9808e02a28e7c05f239d479e02f803901de058c8f2c071237b03148de8734a3c70b648f0c069047d1d8e4278762a3bf109c1ec51c5a38a1df28eec1b9028d476e435877ca3b3019403f475f90da1d7a3ecc86b0fb1475e062874b0e4a1f741f251d5818a1d7c8e9c86d0e9147468de8772a39f043c8e6c0c50e961c943ab8148a397014405447598eb2213c3c151c9828e01c48e3c753238b21ac39a51c38e561e12114c785018a1cac3a74221844200741144199812a06628e0c1ed046d46fe0628799237b21ac3a351bb809e02a28dcc0cb019a0df28dbc06905b246d60f8823e810b019404251b38d961c548d8d12d0dc146be00f802f043d45160269144a25f1c54399c87d0e6621be43786fe833b02540ce43778d9644ba1bac37701ba0dd23dbc6c70782164c28547318e621eda8cbd1970f7146b636386eaa35707ec0fe86b6a3531b2c8cd5191a3221ee28d3c8610f4f21cc3d3472f90c61cbc3e58380a34b0b841c046e98d861c6c37451a383c22e128d0d1650061467e36987168f6321fc3d8519d8ffe21cc414519b8de21c5a8ccc87d232f21fc3d2516786221ea637f91670f511b9635d86e4a32b0bec119831e90b7216c350480190ca20028c9c819105e1efa409c87f1025464643f885ea31f1b0c374518d90ca1ea28c5c58d089211ea8c4c6d306ca0c7a8c3c01b005a0f5a8c2c1f503e60d528c1c1f3053a09ea8c0c51d0a2a048a8bfc065020201fa8a6c397229945f68be8f3908123cba377c71d0ddd45f68ba8f3b081a3cb28bdc139005608928bcc35906a945de06580cf0b611bb636c86eca2eb107c2038f30a2e701ac36d83faa2e31f7c8b7c84f0eb145b606a80db006145ae35e860122d31bfc41a916790ca21d28b2c1f503ee1ada292c6db0a4a01ac25183faa2c71b6437451618d061a2c168915f895a038a8aec59108fd456e35586b10a4d456624384b6903b21ac40e51578b22120a8aacb5b06b232528a9c6c30ddd454603281010105453e43587f2a29b026425184508a5714ac3568524a29717142e1870ca293149c29286db228d44fe04c8391227d451e24e806b084e0e3c1fd514580ca040c2168082a287019424e842b07f545060328103085a020289fc46b0936114289ec6ff070221c443987c8a2771b3c29f86e4a27321fc43751378d761b8c2fd8861106721cc41947958dfe1e5442a8876a26b164438651338c4a091a898c5750aa944be3718715225b217c895c87f10f944a60908196a24f1aec323853b0dcd449635d86cf0dc9448e27484eb0061448637a830306be0cda123c1f905a6091a370c6bb0dc1) (ReplayFast.packedGroup 6 0x492618c92490eb208da997c31902164a3c3ac8146a65b12741fd532b89ca142a912d22504d14ca6245882ea64f019c0e580e2a64b0b3c17b5323884201cc990c73f263f1ff425c531d839a056298dc173243a006c8ec53198bb2181296ac04925a94b3e15f81ed011e0184967531782e645fa98ac2d105ed4c4e3c7875724914c46340870ca61f0b0c902530d81c2136a985c5930e194c2616781cf252d4c1e0e7915ea60b177c32d530389ca1eda980c5bf09654bfe1c283e4a5fb19cc07152fb80b20f5a956c1cb00ce4ab297cc60d07f54bde11c801307cd4bd615c86110cd5457e16e915ea5e7176432d52f185fa0cda977d229232e0cda976c5930a194bae39a875325814ba618787a70f920e02973d21322de0052972c49d09b54b8e39a9208a5c303fc23b80aaa5bf00bc1ec52dd8e0a1a2a96dc7870fc60fa2905c0f924154b6607a920aa59f48bc3c892cea5af0c2409c52d582ea4762969c023043d4b46140920aa59f4a8c13452cda4e201e2965c4ab071e0fea964c1b924e14b1e35087a4a44b48943c752c583964b0e0888158a58306e40879212a57f175489b52bd89a61a2a95dc2dd257312ac07152b789921a2a95ac7f309654ace8b79212a4170adc90552b1a2d217fa951c33106e54a661c783daa5230adc0f5920ba4160992941c39507261ada93fc2dd06f549de03892718e6a1d4c909525f8f621e9292ac04923b149463c1916f029d489690b928ea42305c409c51dd82c64772900c757029d47f690083e6a3f706f48e751f980ba49fa3a0c08b0e8108a60308228a3d301848f447178de21c5a3dcc6cf0f711cae048872aa3e30ae4938472180c61c828f3c1b323cd14962928526a36701849514263811e098a8cfc0f3250545ee24591f8a2eb0aec928516381224a422d1c4990b4544c624891fa90ff1bc48fe43778de20dda376c6c30dd921ee02a917a90f301ac94c41498366052243bc1b324a921ce045927690e30afc8f8486d8dea4842435c6f52449219602a821e90bb1bc48d9485b8de2467a42ac42122e901d602e807480e30174038407780ba01da039c05d00e501e602e80788aaf1bcc2ab45538de6154a2fec6bd0bf917fe35e85fe846f018411b409f8116027a132c08f04c9062e046818a87d3018c1f443e780c60f9a21fc091087d0f9603183e487db018c1f643eb80c60faa11ec061047908e603082388477018411d414f80be053a0a5c05f0295053602f814c828f017c0a3443d812210f2189c6c106250c463608310862b1b0418a45058d7e1412281c6bf0a05140635f8500861f1b041874269811e09a2220c09108811b8e35d86e28e271bc438943378dea0cda2acc6f30ab11556379855490a71bcc898433d8dea0cf219dc6f506750ce637a83388dcf1aec37344ff8d7e13fa38ac6f10e291c66378871884cf023c13346018d7a18022fcc6bd0bf117ee35e85fa90a31b0c8b1407f80ce01fa427c86510b520fe432883e8f6b21943da483590ca20d2423c87310e11fb643987ec8f2721cc3c9476990e61da2405c85d101520be435925e8fcb21ac42347cf90d61f923e6c7cf0f991f063e787c08f5f1f3c3d747978f9e1e5a3b8c7cf0ee120664178818900720bc40147f1905e1fc23b7c82f0edd210642a88408fdf21543f7483790aa20da350c87f0d4120f643f883c8f8f1f1c42948458f8e2112413c7c7104d20463e388108ffb1f1c3fe47d78f8e1f5a412c82510a1210e41288429047213c411480d909e20323bbc84f0eed1c8e43687228fa721b43e9477b90da1dea37fc87b0dfd21d643c86fe90e321c437f485790ee1bfa393c8750dfd1a8642b86a0802b1c9c00a47238e460052947c061251d4776087805f23b94abe07d804723b108fe034823ea4531b0491451ad8db246b2377c6c30ddd460e04b918288a3026422840b1812602c2056c0930159181e3628606a26701a4899424380d2090a120c06904810916034824484f7025c13d450d8d8e14321fdc06b07f50566033815881030194040408780ca021a055c093015502a604980a8815f024c05746058d8a1812305c6c50c15182636286088a271b1c289450f8d8e143a285c6c70a15144636385108107019404146eb8d861baa894c0952251065e04a8196832b02540ca419b812a066a36bc6d70dd145460259150848f01a412352ad85ba488a93fc5bf084249fa955c5e500614aa61279250a41303c490452a78e3e171a3cdc2bb01ea0dfc175478d8f361e32952c24905d949260dd80610632492292cc5b1238313b42b74781858a01840dd92590f024702951c2c503760cd48e083710f031e0442e87c2a39306fc8e447e98f8e1fa28bfc04b22fd01fe024807e8f0b132423d4729802a1ca43c252a1812a072494b529f885614a23a6c02f07b90316062874d109e208c2cf5219a43209a28a0c04d22814a76032804b01054a6e3a680c4a533041424e80e2a52f041424f80e28e831d0404f407f82de01fa94ac08f23d949be3ec87348e8f03149378746a5270b741bc5241a4820792948c389088147a68f480c4a51f0afc8e0528d820a4a22945c7db0fcf21b43f35289812e0b2c071528780ba03143a3886b0e6a01d400282288fbb0bd4071474b818a1d1c3a5886b10ba1cd43ee8073000e0f92942c069059a038a941c41709654a06266868aa4ff)) (q (ReplayFast.packedGroup 6 0x18541f653f98c2a0faa9fbc25b20e94fd616281c324094fce0b3814ca7e316dc2d053ef838e0d2c0ca53ed8da21c529f5c2cb052e4fa60f9827aa7cf21f442f53e58c76447c841861522294f6603393d8a7c74f4c071809506a94f8622c84551ea94f7e9a583e4a7bb3d740b38f44a7b71b64375c3270dd54f66035852aa6b312242058325a6b20faa18ec31d0d260c929ebc055027d4f563128240a7a7025c16a80e2a7a3106c9e7c4fd0a850d261a48374a79b042c0878f46a39b017c8e65275a4ea491a9e5c1ed248d0a160f58285248d4f2605282ae8f1b0adc175878d248d4ede24b860f07cd4e8e07080cf0482007404149ed894627b28f9c1b323e60532415c57d0b8220a441587ff10c6141428084030d221b829cdc0fd01594e5e8c687caa6ff0dac892912d23354dee2ea85fa907b20f441853718b1e1c328c7c58f0a15050e0898194827b050c00d813c8f6f139c3db49e985aa0dea4d0c2d723050a4614889e90e3626824f6c39707f527763b881ac87bf1b0442b43d587aa007c1ef49d18e361c324e0c39107ad26d68c786ab0c0d2686148885113d1254617d88ed8f5e0c3a465c80310e911962c584e70a190a46148886113da48e423288cb13b90a4640a846513ba27b40468091276e1bf432f89a105224dfc2c6939713a10a463dd93b708ca277433088ed12a21bf440a829101224e6c4e093a3279226d49bd870d26e2385a9e4d3b708ca27743dd866111da2544363870d26f71c7c9bd89d0a73727b4046809126da4e544da939b13a14ede4f686bb0de2211c9db89d1102a4dfc14885850eda26d29dbc581276d4f1634e85f8a76f27b435d86f1108d4e9e3ff88330bf21a6c27f53a18b060eac233446588ca274438f93b710c2205423289d126fe1b143868291276e21843dd881508ca27449d089a1278a4dfc42f912b13da1b2c35d86f1011a02444a8884711da13342e685950e26155c33289c108924e9a9e2d37f0af616144e093c513694f1e2738510a77b0d8419d53a18b0e4edc43093a1102a11944e8937f0d8a24629d0c7bb13da1aec37889512742211a232d3b710c2205414887ed08ca26d43b4857d011a022c9b881aca727163436585d9089215a49de865493171994389446593da0234048808b278e4e4c9ca89c10b1614441d183c7079a262c4d084b108c94f1e2b985750afe27044d093c589ce4f0e1e68510a76f4f0c4c589ed0d964edc4e8853b0dc94f0e9db89d1052227b436586e50a6226d49e0c3c7277f139428753b7a76e4efc916c71f24594efe9db870326fe206444289ed0d96134c34185c9277b19942ca8712a7770bec1b28320a76f27b4365898b276e1b921c9c6b10c0e181402c839307ad4ede1488535136a4ece2c7876d89ca1432148c76d052216144da48cb8c86232a4b9c59523510a469d989c109ce1db42b989ed0d96161c4d082910dc6142c3db83cd131619044ee42918eda161c4d093b31382139c36385730dfa022c047886110be1e4c3dd912b276e1c344a888ed052211244b953b9879a18224b9c76d276627042b989ed0d9615a42ca919b06fe25ca9dbc76d0b021c7c4e853b588924d029d9c57b0ed94ec62f380308edb0494046808b0eda06b29d7c7bd275b4634915539b8d8e246638f870c8edb1db44e08125011a02443b58767102646342ac869f12311db63b6812527354eae1399178a73727b435d86f110ea1dbc9cd53a98b2a15aa3b6c4ed0eda27442c485a50ad24e8c4ee86c50e3e4ea438653a38cbe4e8a9d4c589024a023404587050b9a06b43b3920f12a223b4266866313414e9e33089dd274b176432a53a3889226829d0c66311d94e761ae83508edb04943b688610ed24e6a9c8c58d089215a23b6c9ed0eda26d4298938e8edb13949ce8125011a024404581ad0ed61db43b388630fde204c9c8853b0b72262c2ab87b7138226842c584650746142a9cec5bf27394e7e2ee8030a73b27b436586e510c21da4092939b811a022c0d653998e0a1a0a9cbc9c1272b165c2ab5393811a024426e84e70ab22702433c80310ce1b929c8c9ed271f1b2c372538d90c6140434886e492330c4448c538b8bba176c018538989ce15a29c3c4ed0ad52546046808f06b225423eec2f30fb94e161ac870ca70715ec2ac536d8aee4db29c0c13303594dfe04680910ae616242c789c126da26d29bec2730cad4dee0f08972a6f31bfc34686e4a6ef21bc17e920f06794dd6139834e92a3254448c937385fa0cf291dd23b0dc94dc60998918a6df127c26c80e2a6db137c2ac536b85aa0d2c1be536980c21f8490191c3240a002c11c53678122124c41753658036087a9b1c58d0add4d8602980aaa6bf0154112535d871210449adc3e726b349bc03a513180be44c48b8814ea6af1b141125355807603c412d841d00e94d4e2ef8654a6a303ac22d803f013d4d3e22d803f0e814d3601d840507ce4d2e9378072a693011c05553478042065a9a2c5ad09da15a2894c1c5023206522e7c563225117262e787030b914d0e0df8319028d4d0627685890b4a15a299fc18102b14cf6076803f08be027a99dc195033204842b451ffa3fe1d6a948c27f2521489615f81ed066a0c6491252ab8bce4aaa99cc61b0c421ada99bc39b07321ada99ac08f05820cd490c53338b2211ea998c4110c2601dc8e2d1c50471) (q (ReplayFast.packedGroup 6 0x274a461c06507fa009400b85a527660f5c23a93471d7922a60328eca90571f7c901916f240a0024909425d905616cc454806b00ca0974797482b8b66528c454806b00d2019429d8fe713ce24ec12e8ef70466233a12ec8a92946230c415853b081a3f9c4f3891d1276233c18a82330f561e2412e482b9152531c1fe94a301b6032403480651e723cf477c93e509b6100c30984531e5211ac79a94c313ce20ac4ed83cd13654f9645494c4918722a4a51806900ca53749f2867f11863bec7848249119e14ec79f48c3840a1034a71824d29be233c32088c329cb175c30354e380d2019477c54df8c26537a9f2d4a327c9276e31d864113b5538635886ab0a514f969f294daa927524c77d53e580d201ac31680650a764f9479f8ef929bf093446454dda98e01ac032917d1e75532e9b38734a2370b1493d4fe78a7614bc4db8fab8db6527a454cfe7298e446ca6580ef083a10941fe80db019201ac0348067201a41fc87d910d02c6094c26d845308ea3eac01a80710e6e1d0c4398021002e050413e806b002e008c1e682271152415aa65d4a3299614eca6dc1e112ed446e2028411081e442420783fd0822036c06494c7223a136c23a8fb501ce11ac88d848f012201a484180672022016c0b191f321eb52e487a4fe79fce3fb6208840f1fd953663d38314a9870e2424780db01ae18342d8854d29860fb27f3c06b0c633f9c2128fe48c5b18c4355862ca9af164c3b654d5881e4342a69c405218d5346010801702813dc60d3819f1ee1533e362870ca78713942c993c2a91f1b6ca4754cd8d961c4aa64c4490ca9531ea6484230842531ca6551f386320b148f954cb80d64452a64c5bf298e01940358f2ea98f102c2048407298b019479f54c3a51610f2a60c361235152fe0108017027152f61c4843ca97706e48e7534781ae4d1aa5cc0d901ae0deaa5bc861296b1e9c18754b3a8761b9a75ecea903423af2756c1a7033e3ab2a58d4a71e1d46768ce8504a6b7004c002935aa95f114c1ee54ad807601cca55c3af0fa61cdaa4dc06700ca526aa54c5750e2d529e205841721854d3639a87d907c94ba617d92e8a0c70e149a6504380d601a40328ef72086095483154a5a8660c3aa4ec0db01ae01ac033949d0b61528e36c86e8a9431b64a4fc06b00ce1394294549d89da14a2769cf1302ca3b4aa4dcfb91d86019c032949982ba3b4a7dcc16302d23ee2928d2510479525e1b2885b292b0e043e68886a92709247844fd382164732774c2511dd1241614b82f6911724144454ec19fa63b041298fc4a923093c1259046a91f01ac034948d8bae18ba496c7091259522e39d87df08160f9400380728ca719443298628a9130ae411447218e4208e2a43c38508020f92a42c1e929070b1c11c5481808e03ec040547f89560feaa3ec47128f70e4422845638ac60672a3cd1ab23c151de2a8818aa8eb017c0e0922ea8e715948a65471857e08f29a2c1bf029d110e2c68443268951be07d8082a8db1f1c33548cd919a19aaa35c3d300aa1822a34c64d0d6d29bea34812d026629baa34ca1d025e2fd2489c4cd07b1222e44a813311152416097812d120922a645488c30416244a454c213041a22a2a33c861106617e2a32c6cd0dc1118e3318462a8c7012404254278d221a4ca1353a787524e9a4d0c5d925e6268432a546188921202a2fc5d70c0951763f888389383181c30280591381516e2ec826d0cad5166331809d08d3215c3f78468a78b463441a93c50621515e2ba85970aa551561dc83cb0061514e330820d05ce0a52a28c0530161513e04c8097260950ae360942aa89b175ca25c3f50c5d47168e28074a8931aec29d85812475423e8478f9b05024282a23c38923a5511601491e0a82f1644a0b544384260c4aa20c4c70ba12676331899ca87f199438a543d8ce21a127decfbd03423d42a1dc8610f4e48aa474c099012e23a2a1cc311286f1ebc43486e491d3197c97988e88033024c00c80970052089415854358bf650ce41b87aaa8630bec0968310a85f0bec188474f89261d3a466c825245d231ea1688c70c6a2332a16c63d0c86277a4eec9dd0dfd50ae3d49228a85321843d39228a82f026404984cd08fd4e362be86bb0a6221d439388032719267604c80970cc22672484c4df0a01225e04c80950b16505a446c909111a04cc44b4909825e04b448454278a02509618888058f5e2012a0bc4e70add4d5e01a8070925b4d5c15848f790ae20dc2fc48b191ee22c4a0b893d06c224b29aec48f26b9508e1588019005208924ced2f31339508637a8846a817502c81248f781a2034c1b9802702b2024c47b81712816025481248f78126025446ec8dd11ed506e367941aa83f1eec3d9541786be505aa0ed41906413dbe3d78f6ea8370c8437294198e6221a2a0bc36b1301505617e9166a827165c2aa5411813202548e0540f806a01cc9258872a81b1b3c181831124be0c82427c84f110550268158fbf83423e5a458c8b112813dbe43486e291ef3efc0d38f6e91bb067c0d08f529163249c0a288b111ee50244ab82fb0126025c36983210f661ed43d387cb061e0e04102820b05c20ab446e540b83423e32a04c36512ad501e20e82590bea2bbaa02c2cd27fd500e0ff82010d6d500604782b7245d4ffe0f88240a7fb123c1c483ed251611029fdc4930712) (ReplayFast.packedGroup 6 0x1d248f7873523d601c4904899f045a3b8492390849df7067c03590389db30afc8f34def81ae01ac03380211bde06cc0d881b51fea400c7988def0366269c12e8f4300ce01ac1fe80db0192136c807841d201211d40d38f689bdf269c12e83fd01b6035c064806b00423bec26d8ed91efe3c146f78f870b1a065c7b84f8782d203bc01b806b00b61c34988867b1fda107412980710e6a069c7c38faf1f4a0ae423593671f4d3fb60d38fac9bdf01ac0d38dee9e0b036c06483fd09b601ac23a846d08ee3c14743841d1d2d3c160b480ef006e01ac02d870d262219ec78282c71fda107412990f9299601c27f6c2c702d203bc035805b221642c49b392e29eff036c06483fd09b6269c035825d00d2069c7bf847520f610748404ed99db2097403580691fda069c7bf4fed9db2269c12e8fed00d6093c1258253201a42c41519058a01b01ac80a900d20913fb60b480ef006e01ac03380710e6a1d4c0d38f690216052276cc0db01920ff477d84db134e097423a846d1db13c16880841d2231267e4cf806b2086092c8244efb8192005c7828efb134e09740b480ef006e1dd439c8071034e3fb280ac01725a5403606c80c905ed3fb603580691efe094c7d64f058b66269c12e816901de036406b80c900d600840f281a71e0a3dc40ca8f4306b20cfc7ce837f05ee3e1a7a1c25d134e3c140d3806b1bde452c9ec4f05833e035c0648021002e02ac23a846d1e0a3cde9a081969e0b01ac818841b206d3b6606480170152067c0b480ef006e035c035806900ce016c01082a105520d640ca9033202a407c818901b1fea0e1c92d810b1db21cda4d3c9a704b93b860648017053e02a276cc08f03da1c8a4d3c06b00ca3cbc4d3852f00ca01ac0338ed902c2049406b802102f2067c44d8ee11e0a14aa4d3c06500d6049406b8021134e067c0cb8ee0934f01ac03384650a561694a5189a70a7626da798c33f03293cb635885109e4b022c15c80eb0ea13c2603580690db618ba77dc4cd015521de18c88768a5b1b6c2964ee58512027a76fc8270b3d3b363d783149d8f3b1c787841b21853b1e20784011e19097612e8ebd8b2a4f624f3c6e311af469c18848cf905e473439a800300e118c603580650b8a45f431884071e75232646490fb084a43fa464c41b083a4452432c4050822103c88445c5881e1712318c06b00ca45f479f45c58816104488e425d87fa18c412e85c50e3e233c2058405081e23244f385d107fa102c202840f1192235c208871f0e1a01a4033802310ca416c84190110072092c077816300e21cd48ed867f223e1854a4248c99192441c2e191029d6b07b411449e78b8a233c207841100d2019c8419011216a03bc0b181b3049e0ae493d90f4936b19841098315125f50cc30048d79d7a3a2a467c5c500d622a4318825d0b8a233c38f80d700d601a403385c311ae403483f8e9501de058c0d9911504a61c3449790af057249ec876927f0d0924be035802310ca415c01c806b00d241fc12980710e6a476c33f91170c2252123bec2bf0ef92196151886491af1714212841b04ba18c446785c30e3e03240358067002e403c87f8e9701de058c0d9870d136a02ac7d688d7297243ba46bc06700d6403c0d9816301de01a484082c5063249ec4978877049642c404e90590546235a4dac06700d6403c0349081297243bc162927b04963cdc82c499f85c2093c82148cf8e3e0ff403591130836108487e910f13ce172a2e2c25d0c620ff403580650b8a267c7978f2d0826233c792499f80ca0ff44cf8f3907fe233c794499f80ca0ff420384011e4e233e38f88ce91d74f9c91c48cf8ba2232601280170a1216441eb45c584ba18c49ec83fd01ae01ac0348065004a008400b8ec7221a3b7c20684191b963bdc7928fed07b23ad48a585c50cfe18b47998611133e02740d088eb1dc20d640ca45c580ca01ac6e5914b00d23bdc2e28ecd04a2232406b806b00ca008c43283590286068477048c98c0e26d446785d70c76232276fcedf00ca3fb475c4edf80d2019477d910d00d601949af8f310116019c032805b1dbe05940d980e91dca19fc7a182c7092e18548e74ee580ca03a40338edf02ca035c0108f090b4a065c89f8ee4a6bf01ac0328f3108023caa8e7d1cd105600441f6510d80d60194797910d22233ca42018f3ea21b01941fe8fed1d6e009400b83d91e7e170c2e2910d00ca035c88883590286473a888c5c30b8a443406c80c922220bdc766511180d2019477c806b1e5e184c06c802322220a0477f827b068a473e0d08ee2a223523c475510d80ca373c3864fed8192005c0554fe78492522279ec4e5231d3cde010801700464d7c1e681409d9b01ac0328ecc9e0b16940cb4ee580d2019c032840d1dbe3bec79b8ee5057206cc048848f239d3b367848f05081a3c1a764c16503660792763c4cd04b93b167b7942e9d7b009400b86c70d8a0f6a4f3c025002e11cc28483d6921315dc484490fa86e48aa12ec9e704ba528c4e98fab139e18ec48749e7a9a218c24edc5932655271e3498310921f0974a5189d3121e276491c893713672184461c7a7285d22a6454842108464452454d10d084a4442318c8a900ca01ac3188ec691533fb4a5180651d9a097446188a8923b523c4e348c380ce01940bc48a980ca22a420384011d923b14461889b0a82)))) (q (q (ReplayFast.packedGroup 6 0x34eaa6fc59329bd53c606f837aa9df1a448cd54ed8132142c1c8803102261432a75c6bb0d7a3042a74c887287d539e0f08cdaa9c7343c0f08da4a9bf0f3428554dd8206020aa6cc1252455534609283108997132c07154cb8d861c7438654c7865e3902a62c6d306ca1c52a61c6db0a4552e68cb92f0a91f1bd4a0ac6c1282917362c8871f0b9946461b0923923224bc2a45c8031071469e91591a7247152261cf83910c09080610081f30c0d4cd699a8882a58f0bec963942ea9071ac43558522a8ef50bca38d1990e2951be1e1945ea8c30e8c3025459838a04640cb54378dca140643087a70ffe14029fcd4b70dcd4b8637892e0938f211c3938861231a271c37148cb9196140a9fac7a5061d4fc6a6c8860a7cf00c418493e589e21ada9e5c1190a55215642a869f25a5215609985028b8b171442a539589e2048a9bfc0590449413e2cb904ea6ef1904475535f81f21d1a4e8c6c313a14d6e00f8224a6b307846be5349979607846035347a7ce1b924d9c9b322494cfe1e8821d0c114cd64319238a6634634188532f8d761afc5fc45cd899a1732971d18d285d4b86423886124714b4e0998310a57b0d8443652758a5e14c46a2524982660c52904c1db14a13f767ec85bb1fb947e609991cf8a0a201418a51b1822605028bed2430e291406280917b8d3e0c428bac6f526ed277635f813313b9458e37886cb2475457e36586cf175944ee1948e76a27314bc2988bdea26314c42998a20a23f161ca2c51198da64dfa88bc1cd267d44561299330a22706ec99a511181e647e23dcc6f50f71403e079900e9d5718d4755510f81e6522a886c0f905e1442e03093f4a20f122c9f8510181e64d6287fc1c1226140460df932e9e4b0b149244ee58126404201ec03d1dc923260308f2490cb219446450fd837a51da87dc58d28c143e624b93f8a1eb15d49ca50ef8e3e4af2131c2c104c543a607b917aa18703d48ba50b5891e458a2d1c1c30b450dde35d83769f5b121c7d64fa783923e9a858c1c91df13dc607e8f7081b74ecc06d50af85b64f52856c36510b542ae0e7927ea15303fc055487381ce21ca851c6bb2275158e0e4856291d3198c4745097808e51ba2e7c1c90b9d425602792e0a12718543905085811a023c9b95083895a0b5c071508184260a4a83fc1f123c141f62d285c6a0f718e4106866126f5416e1668244a0b300ac00d82248e971d2c000800d27bd415e0f88242a0ab00341f250498bb2181a821c163223540e60788720a06b0e141f440af81fe02ba3cdc27f0f351c869ad8720a06712b40e785b0a06307b4a38501f80aa050280dc58f0a19405608285c88b8b17148be48558b8a3cec42a8f3e91532f6c0998d288b8b17144544eb99d72069c76745638242158a808c06501f6457a807c4210b7e12e2806c7590299402e0f482c5046d402607d93489feb0124088816f0275088e0f982229fdb139c2b541438392050a7f3c5e300613ebe36591b10e253eb61c3845508793ea602284150bea0eba7d3c4a50aca16c27d2c11924393e1e2f284470ca93e0e00f81389eff1b6c3144f7984e60aaa3b0c76103153dc614d8f6980a602a276dd20307c93b5e32f85f89d571b342ea94670dc5269e17d913884bb175431a86e310c220cc42c86f70bf108b630a948280b7019c12e822d00b6269c20784112021269e03380651dba101c2008edb1dae269c0d38eaa9e8715dc26f84fe9e831c4c89686e49e6307a47f34f07824a4eca77cc565032d3ac60d38eb0911306cc4444ead843e1822743d2470f22500244dc1a71f0518c60d38f7887c7069c0cf8f7480b70f8c116805b081e09742088865134e069c7da43e38c6208b206dc06700d614ac06d80d708ca16c202dc22d0c62097402d822d02c20494035806700ca05e4295889b0b4a0f8c4d393471d0d226e44d94a30a762282743c0651d590f8e206935e80b70974116812507fa019c0328f3102f2016c24483e3091e3ce444f8f351f563a1c44a8f29074a224c0d3846d1d6d016e798806504ba0494033817900d23be4116805b063252e478f488981ea473202dc88903660194085805b1e0e47bc07b80e91e723adc4d391109e0f01a40328ef905720b1c7838f410cfe18c2798c15d04b93c160d98efb8216484a770c1c124253a1e012801708d644fc23283d69bdf136c9d983d6934f032400b84750155267e20e8e86845b37bc4d3825d02d203bc06b80c900d601a40338021002e069c0cf822d20fa402c7d49035036602a40ca827d0662267c8e5829b20aa425492d81e9057e49d24cfc02101ae0654198806700d6402c034907d215a267c904824f24f61cd4875878b27de4f2c84a422d934e01ac0338423201e269c211806b00d2420412e89a708463bec0d3806b045a3eb276cc58d08fd08b606b8021032e269c12e80c9002e02ac054822d23960a6c211841700d63c1479884711dc2416484b809104963b62798c423082e01ac87f4f0580d6122c2438ee108e2159487e4ee180d6442a116c1b30042035c0ca8331084605a4077806b133e3c14770822d090e442a782c99f0192005c05581b3082e05a4077806b08e242a4127927b29724392770c08f0122424c855834b049e49ec874499f80d6008415c82c5057e428c9f79084845b032400b80a904fa06cc085816901de00dc035805b105e) (q (ReplayFast.packedGroup 6 0x3422b31c7b51105598608a81170d6d597e08d86b6aca7594c82f82531e0152e691483612971597617e82fb1849596e45f863d139d5966a149238ac3f587ca62565784664622889c1ed2225595658a82331b51579637192392bc9594e128825b1de559461198b98a66b4cd4a66564f8b561722012c017004a019403583dd08655936b2685350a72281ab26cb610a822822b07c4df0aee583ab25c6db0c5524be497830eac9314a498e8522aa0b10d4a8291d8ab8b084cae2564794ee15e45335645819a032c1bd53e3898a13649f156438b2a42b2b20c2cf06f558fe1b28380899f0eac267563d97c60e9c5ea560fac1e21bab0ed61d0529133e1d48d22897f133c25f80e2ac770bec2869639824a459aa52d4a50bf53f9e36d86b70bc23f9a3c2c3c10f0958de34f8554ac6b1984b1a47798ffa1de29cec86110be2054895939d0aa94d1e3659346ac6b1af410987272c4b20d48c68315061e049434e96250a2158ceaa18c3c9d0f0adc74356318c6a190c589562f900a140ab16d60f0f4958ae57c85791615559e1099566ac53165438b5567aace2cd2147c21305ce0a3ab13c69110a558961d185feac471d243f38facac4342b4b0fd1992a8558763cb883a899714bc1d48f4287df08cc30c43a187de0e8225ec4bd09954ae603592b8ac370e8c9955619809e04fa10fc60500b2087ab0bc6e5225a1c52b0ac53d1a59584e06f84daac2313bc1f883a0a2c71aec8b1560f902615528ced19d0b815836a2a860493d30d544f48350ac170b9ca4b457d8afe15f45f15609908e22043895607908e220438c56058bae57e2b01c6db2895580616d91e0abff0fd421a55fd85f6459aafdc5d70c1157e61fa8f7eabef0bec19055f589be214aaf9c01d005e0f5a9bcd3790f5e0c3c34c86932475504e26f94129a5734ac31d863d15d557beaf795dcabe314c429a853914b534ae6958647160957be29985371a7d57b66c1853b1a5d57ae6c1853f14e957a663b852f1899579e17d86cf063d5786af08cf2abcb1b3460b55e385ce0e0289cd13917be302c2978bf8a273578c89c853b17a9578e5ec853517e5578629d8cd4abbf317c29a8c46abbb29f452f852f14e5224602d8890a393574c1a74fdb9ffe41c4789909f1fb642ec162831902be03c48e455db9ffe41c4789909f10ee42eaaecc6cb0d9e1b3464155d786a20d4c04b95d2abab025404b8352aba70c1c1848030a2cf1b048b3537990d24de2ae8c34f0c9e1ada46bc8d72471534626e869f29a15256a4a8714ab9f082c18755cd85b618baa68d4d10a21572e1059542aa171b3ca8555c986ba44f2ae3c09d1bbd4cc6998868d0d3250e2ae2d2392b8744dc430869d2969529634994a4ab830d7439755bf824a1db23b5c6c10ed61dc48c686ff0d320c42adec66104262542addc5930a1556e61098211152d56de6d681e11a2d56d62c0857b1b2953c607094f0ab6716042bd8bfca6631aec99855b18d7648eaad7c4b10b8156b63208ad6ab571acc1a755a9ab1a3442acbd18d106a0c4cacb85feab4f190c55b55a58b16139c28584652b470e44ad0c05707b14cc6a8587270d264cc2acfc4e70b16142aaceccef013a2d72acdc2050c0d56662ee821b0c0d565e1d181250a2156562c08c0a8b7b161c2c08d648b6b16f41b2912510be16d4895885aab231604ac85593824a1192ac8c5871ac1563e2c085871acd56360f08da6ab1716042c38be6ab13161c5f455878b16139cac2c05900aa1442ac1d55517a14e768d48183273925463608950ab030d9489e557f85ce44f2abec57b0b0235d2397c72f0dc555ee33282e10d114ba61b292e8aaf319844235577842608445455575904a1f829c6c133271955ce8f08632aae301641ed556f8c7a2c2aa9fc5852a7d55b60978a22aad7134c2e45425a84a1412ab4c8430fc1559e1088a98a58f1b5496352278baa1b34913556585f61b5435055638a623022ab0cd270c8e2c029cfc60b0c0e0f449cf555f86ba4692aaec5811afd556e0f08b76aab3160467955579b06078467d524da49a1a2aaaac1e1181952dea5b9124aaa70c54188869f0d26140c2fa86e2aaa314d4892554f89921a0aaa6c4ed0a455176266868288cf119ca2e85feaa231b34a88554b83c2360aaa4c0510161551e33282e10d0d5516109954385f60c3a766cecd0dfd5506a72862d236a1a1aa9fd5351b4d54f65e7953b83c2302a1cfc02f003e0e7aa9cc1e1165954de08282f69d5b134c341495192a21bfa43ac79505251fc604e88750fe2119a1cfc39f07223ab2a9ac5312a1954ce2c285810b0e353aa98c051015554be2c38d52aa5b0b84342552b84222b92a94c83910761ebc40195210625549e17082aaaa4b14c4a1b54658c6a5192a91c2ab055e014405580ff0d15548634f8502aa3f30c40f08c54aa3b33b40f08d64aa37358c0f08ceaaa33060c9c3551797ce07845e155158936129c344551389ea064c2b5537b84224deaa88c6350dc51a5e3d687af10061bfc34b8502aa1f197c75548558dfe21d43d7880310a945ee8bd8502aa1b04cca1b550b8d8248eaa1bd427286d542635386a30a45541e1a386b6aa0b10bc0268434aa0745e4a80c34f038e065aa7fd1690bf552de17d94b6a9fb029c15754fb8db61adaa7cd22b06220bec61354f78c8e18ec58c54f583c2076453d54f383c2) (ReplayFast.packedGroup 6 0x46fe15e91bf22191e360f5827f0f195d1601683d8a44b3d4c7a28f471e9648947a6566d805e00b4b365241836649040a35743856e0bc2ba0c04b0c0a0892b9fc1f905a647828fbc11123ee0562b9ec049027d5cee6d18d850a6236bab9cc1052e6f10ac0415735a6d20f9cb99c00d002608a2b98d7311a16076c52a573183c2076453f5301880e4c02abad5750cd50c8e02f806106455cbe2249362ab870b6c12254a5ab861a3ca5255c3ab861b8a95fc6cd257d5cb60998585286d5cae16d93fe96df2dbc546521f890e12d25b8c059044d2dbea518b730c7a190c3238b7116de2d7c1fa86db0bae517ca7283cb243e18ba38ec71d10a15ca62698436909f213c8cd5727894a1142b91c6b50d5e149a505d723141614c4504572596f62e242998a0cae4714fc29c8b76ae43177c3155515aa2a19cc32a571f889e15a2b8ec4f10a515c6e9078338ae330164b5b5717a326155292fc6d324bd5c5630a861121a140e615c9038802b0e1c0228014a4d301749344efb83823beab89c495290d5c462449486ae1f025c16980e2ae1b123c1c483e4ae17046485857098382053ab83c4fd07595c1607f849b08da02ac00f8450a9b7176432b4fed8b163fb275ec0f100e924ee39d80729187177c9be48bfa75e0ce206dd1a911862202064c6d9117e032449d853f0a62008400b8ebd0272036c44a4ebd80ce01944f7c32902fd24eea6d88be81af466491540c981923af4a5180d901ae24ec4f7837b06ca5c0e19490ba9d7b1b644bb497d86be5bfa064cebd019124a635786ad0ad61c2c1a848f98afe211a064c6c90d5603240358067002e5c0c47c892912fa0bec29593471e820dac332893f0caa4df47d380a907c650e2b81c1e1117d5c0621c8654aa1f04cca17489daa1e2272b7fc2fd0671596e29f96f493b30c0c18f49d3830621aa4e7c3c70c0925a68b48ed68a0b1614282491d8b1615a245fc8bf123a528c4e9493786060d7c18f491d923a273c366965b13b21b8c42f912b27b216544b490ad126d2476b7f864312395bfe03580690c5a19944ec8377126e0d944b4537586b24dd2abed37d04e656aa805c3c728bd1ca60f487292015443e244910ea21b0af48864f0582ba3c123c2c5930f093de62c2957c9dcb073c77240eb86b23de201ec0eb00793ee62c48fb8adaf1bc4b6b54eb8d8253aa4d3c6c1134d48de35d923684bb1af412e51f380c247ca3a7c0910e9d47be02f91eea3f702348fd482b80be20aa8fec61523fa08b2b7ec417007601cab7dc7830e7601c40028238a7bf058c887840b22de0524008800327bd52ee04694baadf3012c8d055798d7a55e22bcc5790e4d5bde099922aadeb04b4a1c56f38b2e216ab78c04d01095bbe7719017205e40747fb824b22355bb6049809909013cbe04a80990add21964328f291e5e3cfab75d1392bc257b4b1095deadd31ab43578122adcf03ec05656e58bb60efc30256e38c762eeab70c6230d6d5b7e26f8502adbb16542e54a2586c22892af4c1cf06f1577eaef95e8ad4f5a9c68b549997e63d0c5fe547186c251c49144fb98b4a4e1a761cfb929323b0ab6dc2fd2d8d3c1e783922a96ab3d0c5aa56d98b4a172ab6bc6f30dea32f2b6ac6710cad5b4e349919aada309fc97856cf84c24bc29f2c6db27c95b3604a809706a95ade04c96b6ad97073c1a856c98e0a1a1259bc36506c22cdab63c36106715b161af8bacad8749642b656c185960b4432b56bf8bb2539433893eb0cad5af619690baac27032cb09568f8bb2181cb4796bb80b21812695cd2b0a6214d469e863d15d9357e3318d5e843f1acc0fa821ead73071408c8158a6cb00ac9b256b7872200c2b5ac3912a2a1142b4ed69d193a14d4657569d8a625a72b59c59511d55ac658082331afd5abe9098009105d5ab62988a3a873b0e7422855dfabbe14ecb435673a336216cb3956ab9e26427c12790708a9f1eec42c854f06714cbe360932ead5312a41fd53bb8da64eeab53ccd106be3212b52d19924515a4e2ec93a50cb607ccb4956a3888a11eab50cc350b2e30da797c4031e5d5a360878888a4bf550c92f93baad0f310c6238531189959a6345968d0d095076365941d271d57beb3495eeacdf0d8460e4ad595862b541af8ae6a4bb5a1c92e8ab2a92359bc775949120815a7e173828cad3b14ec64d569b841648a2b4cccf906c232d2b4bc1cf0a555a5620484231e1d217631d885cad27196cb48c67504f52d865b1853116c15a3e2ec865b249e181ab40cf4316fd48ee35d95d9247514be5b48b890a5e2deab37d6812cdd5a3625084daad17127c26d5689a14a3c841279078ad0f0d941b58ac4ad0b0b6c1205683ad06296429f8d26ad0714e42988a5aac2f1b2cb0b56158e261c643688ccd06c2344a7a0c6cb1e8157be64a836b18795776af795dd2c2a3602b40c25504923bcab3fcf172142093c83a567b8e2a59ec389567d998632d42978ca0acef18ec54f56758b2a4cd2af6d6772cea57b2b3dd4c506c230942cb8c22a2fb0d848be833aa2eb1b048ba55e9abd23192b3cc53118415786af08cdf19f214bc68455e1abc214d42988cd8acef35346c7852f1b5959d629a85311a8159ce3688c80accf5314b338714ace30d7c522566fa0be5244780566d86164a0a3a5c0630e9559ae645836b186559a61b2966786c230aab32cd010b2e))) (q (ReplayFast.packedGroup 6 0x38b634e830e89f75e645bb425d84ba049427d818114c71b0c1944a09ae9e01ca27dc25d004a1c1c35187010d4e13ec27e8e791d1e05cc8a285d1141210a42944a098d861b1c099913889f713ec531825d004a28240b98e7894130ccc2df80250d461a9c2948e2d212e2822716c42b1d3d2bae0d38de494c70094728825d02b6009435186a714c60ff473c81731c5a3c143ae88110a8616fc94f8e9e94c71b14025822503e60884384909722a20aba509c7d9100d18be35186a70a5113ee38387010ba2040c2e585b30c5e13ea504c1a71bfd18be12e815b004a0ff42a18e79100e05cc3a98f051c5913ee84b808300365d44bb9425d82d60972199c6c50d8e35f4580821117e5097612e86c30d8e0c3653981331441097601286c50d521c2436186c7061a285c8988a1d143613f427c84fb0a6a284c51197bf0d9616542d28a190c5e287c91c88eb04ba21849ce8815141e0ccc2aa430d804a5f0409986c713fa0844383830d07462824538862f14b214ec1d3979714c613345754a098d4a1aa438486c70d9a544495f920d10be198417e912b141228ec9be82730cca0d3c53a835d27d90c3636389fd04225b5453886cd061a1a7c90656d58d8e27f43528a752f5a571451d8a0904e65b52abad57507d55f0636286c714dd5efe38386a30e021a9c29197b70b8d49be937970caf331984bcc430d8baa1b34371825d10c20c3441985fcaf7b01644ef57bb88e20f7245cc433086a22e4bdcc47526c15ede2138e8eaf6b175447b56fd81e65bf2bd9c5ab0b9558f636286c72c7a2fd2b3ec1331b0157feb4e967cab9b1b0c36391390d8a14bc10992759b0e49d46d2542d8a6a50b2a22cd3b24ea34a2a16c53b1af92bae38387010ba12a16026929893bf1b1436392989397037c380849f22c126de5108213150526c60aa8178935b1aa438488b5ad9a22c2454c7072459009645a8025115214d445a86c5135a04cc554862f0c6a2aaa4d6c133153d22a601288b50d8604cc556413189ae1a2a012c8b5115218e43218645136e0094098862f8d461a941fa86290d4e148c2568529039a18bc38086792f6e26b2098c6c3150a04c460a4025916a18e43218645136e1b0c01289cb0e021a0c3528f092bfe19dc03e89b0804b22d431c86430c8a26dc36286c30d8e130c26b84c9004a26c44e5c133182926c635286a30d4e0fd429486290c5e05544d849b78d8604cc5ef49b18cf25112454c8b50d8a1b0c4548535136122a645a86c50d8622a44d8c133182122e607f80fb086922a645a86c50d8e14c431e8539117226c4454806b0c7a1b1438086c30d8e0fd4b9d942d136e5ecc2d5916093631c1c36287010d861b1c4d883f52e7626dc2e349b18d8a1b1c45448b98d8a1b1c45486a70d46148c29481cd0d4a22e426b849f136257344dbc6c50d861b1c269973a9363019c36286a50d4626b4071862f13bd26b603394449173073403387070d8a1c0421a85d114f6272c03e9160916b1b1435286a30e021b0c36386a7116a22e44d88d87135a18f43238d851a525ed4bdc48b98d4a1a8c38086c30d8e1a9c31c86430c8a362c4db89bb2f7634b245ac6c50d4a1a8c38086c30d8e1a9c45a8b0311722c1c320863515d62c14bddc3f52f7314a43148523039a12b433c80e32f6f135c345810108695ed636286c71a520fd46c257b38e0e1c0426a85d0a37f03e48df57b18da61bc41b5912eaf5f177c32b57ad842259621f7c6d507dd5eae1a685cf2ba15ea608990b0af4f0d7c89083812a4f0984a9357a58b0a459a977c2fd25dd18ceb9f8632af470b64a3c57a1acc200c2bcfd3632f3b050c2b4579984265292bcbd7970a6a5e62ae6d5cd0c514b7e00e92deaf135e243b6579b84225292bccc50b14d95e5e29a84e514d95b2e1b586cf0c7a2764a0c9238a9270724b65504b89da0e724ecc23313b1411682294931ddd4116822824f0496412a822d04504aa419217fc2ff06215e5602e80f1056e4a6a92bd75704aa495aae2c6cb0cc25712bc9c4e72e5d5e46363858b0e195e3e2cb94ccaf1b16240cb56e7808e5b9a908c4e50eda4844285578ba766163cbc4c0570a155e1e1b58303066d5e161398353069e1acc08f90b10cb55e0e2ef96d4af03044c08b856aa6671334999577f8ce24d4a7b6c1a71ed95df685b861320cd324e162823a98773454649836b1875424e24b9092a95700ec1c3845b29565dee0738074aef306d407b8750aeef1b541198936ac4f165c89588132c4e1c4a76bc3a71dad5dd635f8585108d3fbe30986151fdd5dce0cf81a71bb15dc600f8082aedf3d740d08fc0aedb3d547a58f57092e07a41c2840123f93db60cf8f6caed72c6c5568213152d2c96105820d182124864908ba704162d0a490c211041a2c92478c9e311e2084c4905445a88a038ababc0392ead5da612d80789fff00e40394ed39da605b40b18ffeadf7093cb7d57678bb25b0494b52118222015c9085765a80609eabb1c4a50aca51eabb0c4a528f55d7e2a68196aebb0e541ec5257a4ae0baa768ced11dc6058c7fb575b857647427f9c1b51fe55d6618c814caddf46acb77575784aa01c2ba7d74f0e755d56ad2856eaea7094c3098720aea342c40e48f36ae9f20342a1574d806a01ca768c16d02ca3b42ba2c01b2e895d2e1818338ae9307240ca57478f42430a5b8c60316e1) (q (ReplayFast.packedGroup 6 0x390c6f984510aca37640cf901f1ba9390e22a921e9c4f054413e802500761b0c7138e4b267a1d1439c80731c63056ca634e2780761b1c4d880730e6e069c3a1901f267a38624d8c6c702b605a49eb8e0a8c5319fc35286a30c5226c43154b1982da60124d8d73f0e9b1a9432b46298cfe1a9431482470cad18a633f86a5004a18a43a682970cad1d3636286c71ca2394c71e8e450c22094c58c8af1160a13241d58afc8c53009433f86c50d4a1a8c36382f313620f5421386290e9a09049bf8e511ca6391c71e82c704a6424a3a6c6c50d8e00743a64e23858e094c9434dcd8d8a1c2417a87dd2512024ca1149b1804a09f422984c908ea373414b8e511bba00d443987450e723a7a0a8c6c3065226c4363815102b604f20a8c1511362044436290591c82044c71880ef1c4e042496480251ffd26c64d886c3227526c60a8806d0042009c35186a704ba382c4d881532ee61f72705c6c3065e382a4efc0f3264522a612e8e0a8c5f084458a415185ea006c8bc808322c2008401386a50d461c0417994470d0618bc33b80e328961c0434181510d461a9c31285288c5f44c4179802b04821c0417a801b22c245e4a2386830106056c36290590212008401386a30d521c24353862f13be392c71e86131c8e12ac07188a91c9a055429381cf1c46524c72180f70b7e0c649208f3318f1277e179802b048218bc17a801b22c245e4a2389df0d860ca473886131cad277e01582410e021a0c0ad8021004e1a8c35384ab01c6055429381cf13be072496a8e271cae39b471881e9049a3c92317c2f30056090438082f5003645848bc94470d06020c36290590042009c35186a70c5e12ac21480e31152055429389df25aa390473785f51cb118be17a801b22c245e4317807f02e60464718819f1c15511e00d80830042009c35186a70856130c07181510a51396636286c30d8e2c64b9d824d1cb145e636183291b8945868ec98069d3f1b0c039807502b60964a6349df8042009c35487010d4e45840e681c90245009601291793012277a6e6c6c50e121b1c158892d2ae1277e3618329226239c47378e75082245146e24025b0120ff435286a30d860bcc012867f065239bc4ef9147003a511a012ce9f004a60248bc83fd0e0e1b1438487010d8e1a0c6e68e892f2e0f54ba8967e9d3f60248bc83fd0d8a1a943638e8f1d3e0f5433f846b0ca96026c04841b301b1074751580b8932479ac04c6c3065200946e258078d860cbc6e251318d8644c2496c02f003e24b2c02c6c302b60cbc73b556d81d2027a012c3fd05ea020c024804d2ada601470880251d1560161fe82f501060124ab684190106012484b98039bee069c70d556d9c3e09747515179a2f210542098ea2a2f30ff48bc90972ada5d4474784231b915d4602989deaadb12bcba884090846372a8bcc701095e1a0c1fe87070d8a1c24363956d07aa45e4b3fc47f0ca20ac2ab6ce8f083e3a2a8bcc7070d8a1b1c1ea805908fe0e441ed4ef182b604f419781691c153bae161866c9d7319c4b904eb1a39a20ac00883e49d5f3abc828907504963c5a757ceaf04a609347754eafa08209647794a27a2f2071c1a74a25aca659fa2aec1c90aba066244dca25144d18c675f86311d72226c1278ef08c633abc129825b0c613abe7588251034e3aba822c1332ad9087e10f82209f9703fc23b968a9f8b3b3c4fb4f8b8d6e0d1c32d4b558cc20ea45aa4f3386c20d946124ecf83b6076456f49f793fe07844fb4ec18b625b0c0714ebf9d823afc767824f1f953bc60d38f8a9d7f3f141288ebe9dcf41147788f331dcd60062fa8d28acdf0d94b3757ff98ce32dc1af8cfaaffb2a74abb8ae09de3411412b8259049a3bc2bfdc66305255fe6b6097f78cea1a12bfac6f10dea328abf9cbd9245632725afc65f16bd5fc608097ef809a020abf6c101010d5fae4e083d488df11bc2ad9760aa4304cca909166918f5f1c46354fb89ca53eab94c3a32e515fa635d913c918f025cbc188c6afcf026404b809506a60d5c38586b50add5e9609997a4aedf0f8cbb757e58b260f34b7648d18d9644ba463c8c711a15f8e1e3932aafc30264049847ead8703540688099012a5b0a7e2c25304b63f12a23d1e10c55474e01a864b2ef6211439f503f8e0a2142799c25304b6096481f4ee9891e511a0c3d2032e1906160c2818723a52346be388d093d7184c79948d1a94623424f1cf490bea3d52468c9e3012e234431c978313d53b9e7748ee6afbf026404b865aafbb480c1f357db812e02541ac8352a56f132438587050786120c30591cb256d4fc6321821127e248e2becc9ed265a11fa9dcc02f005a0c2a319c5d70c653cb62c983cd1e5a4ee2bebc5810b0a32baba4c02d09e64d8cba48568afab0d6414d82cf06aa071c07157d38dfa5e6e321979a995b15ec2c28cacafa315ec2c08cb8af9f16046cb57cd8b0215ec67e426f86b25f2c13791c8af9700c40c995d6af931764016827306124df49799179094e064c22857c7812e026497957c584e60d6407597c3856203f405557c18bba086c9dc4301860204a418857bf8b02211aba8cdd12ea23a7abdec29b0e59492e9258872adab5b545fc5797883a108c2088e892f7a3a4abb9c527095214a2ba8c40b1d2d5d3e0f890aeadab0eac5f6539d8a3a10c295fc6cf1ede550a898c3291cf1) (ReplayFast.packedGroup 6 0x12347b1539983f207c4156801d2e7237ac9cc82b0a84700a40f88f49280e07e400e80831ec207f4214860913c6503c942842b1eb63d742df964f1621503e7a68f491e9e0ab413f940ea80f07e4102810302023d3c1569406a81f095c549540783f23d3413f8f5d1eb616fc6ea8a550b923d8412b8a90a6ff03cc03a4811902215229a5c0f909714c8e2038f5ca54b09fc95252d5892e0faa964c60f1eaa278c20193b72ad21922943d07f1e9149ee1c483871eae3d5421497ee9d6b023c75a52419e9a47169b58f46a2c304649f74fbd82063ef41fe929c9f7b03d47b082c7092e185491f91c5109619bc3ce810300ca5cd417881af06ce3d4c7de8f5f093e4f4c8b0523f84a23d8290fce7f1ec139ce73987f6a38b185424b9203242e0f9c009822ca2c33d3415f81ed0c2a08e43c391611ec13db607a8f6ca2c31f8c87c840d1eb944ee032810322634c1c831c8c71ec13fa60d98e9a9f7b12647b6c1b71e4b184412882b91d3e002c11c946d0f0d3a7e15c80611199388e3088e9f1c453bc67a28ea78a3a3d7a750c107036a4c1c7a94e9f8002002c8e24e9d8122121c9434e9b8a3a3d1274ccf4527ba49ea748c0331ea13a2612a8f489d0b0dfc7a94e7f857a183c20484892ae939d6412866a9ce7480c1f54e5d9eba10347b04e599ea2394e0b98e4f9d52392e2078f5c806706c40db81b51e8e3d7c7a985170a3e375401997a31e9500ce28e936b1e9a3d5cb5c81731d523d74207815b006639268558f62806700cc87c8007269500ce24b861503da023c163806700c237548fe83e70496480c3f18f490e7e03bc9028e4902b6418c0398f55006606c40db81b51e8e3d7c7a980950232147c28b916506924a0c0184e49ad72391e0d88f469c8b3d841268f49262e3d42426c2c9091a0fec28e860d1ebe3d7438881c30cde441c411884c9c7b05cc7a84e3b8c2a0e1424b83ec842f07ac13f8217248e38de9d796fe9c6b578c9cb95ce9c635774b4195f10a8214ec5364e2789ca149a710ccb50a66330a70ecd050a6233d270ccf6d1f7930ee61d8ccf06be320a70bcc7f1a220d7c6654e1196ba30e41b58c9096bb0d941b08c26969330ec1b2836118512cde59b8b3916920dac5ae4b37966e2d1c1af8b4e94ab145428d91aa9467226cb388a549137226c5194e0babde5a9a702d5ef1c0a0d8479983652cf13816b3585311c0730dc1b58c8e9bff33ec68585311a2d37ee5cb8b8b0a622df26fac6a70a4d37ce27685269bd71894ae14a2786b2289a6f2c48b13bd377601292649b9b14c40998bc8963333e40998bce9417282cb924a75a08a29d2575c5210d6d2aa65548fe908b63d6a554c45f08aa3d624d8c33504d122a601781fd0c0e0f7225ac5af22990a6e1c293b682a31d5c782402582a2009425a86c72e7a0a6a25aca63004a0bd425a807f0d7322a473b44b594c600940a886c702f601240a04025804a45e214dc6c3065e0a6a241c4890b7e101c25c4333803e0fea10cce4d04ba3812012ca63004a054436382192c320a6e705825d1ced0866241821904b239e210cc15b01de120c012829b1cba07ac01c82f504fa01c439b873f0ef61ff410c86b908a60ccc73789b108ea39cc73a8487096a0ff420597511ce11ae69b08e6f066717d473c4025804a298c6f24025866603cc0128483163212bc3848205056209f4a07845914c61ae242ac1b302991ae63808e730ca21a0a199c6c30d8e3bc401287090906081415881510d8e0bd4179827d15d604940a0801700ae3774073940f2e9a161c39a86b927de21540d08e35066638ea42ac1a11c6d1ae6073808b00ba1ae473f8dcd036a068471b865121623a8474e82c9093220ba35cc58701ce022c02e867f0d72116c1998e9b1d4e3a1424d81a1059206d49448e3b105e072424c8ea486671b1436186c704b217d4a038b1b16062aa4269952506651ae60458e7d1d2206d416481a1105e38d424c92a11d190cce36286b906662c5c5538b110de217d42f988549bbb1b1436186c71bea37ac6ff82590bea501c5818b1b1552134c2c2953516212bae012870909060814158805d02a22bac70c8dd50cfe039cba68e210e6a022c0d08e0327de383c0da82c9105e4d9c24c8e1721623872575c6c306522baa6ecc0e7281d3736744845b1d3126c602986c50d8e389a496c4551c8618a63fa87e7087d120e0778025090618a40a886c50d8e0bcc13e8dcd1c963a2491f829700b226c46fa892d295e503a6e6c48302a21b1c6f98ddd1b9a37ac0d3901f1c2137363628059044a008c3638297125a0f74229815104fa26c480f940f1baa00dc039873f0ffa37340cf8dd89b9b43a425a8dfb090a07246e64ddd8d8e39146ee81a71c0a38be02b81409be7120c36286c7054a39140298df31c4f0e44bdd4df389060a9472280531c4e05443638e491be601cc01b81411c0937ce243873f0ffa403c72644838c5200ec24182a51c96105c71380730e721cfc3fb8df31c8639226f9c2a51c960a6c0a886c705e61f8c3fe90e91c9e12946f98e31014e05048588e05033e38ba718ce311ca137ce2b28df31c5d38c6228914d005e0e0c7239783048212241f386131c79389e3618e309be71b1c0cf8e050e9b013c0a044838c5200ec1d181510e0e1b1c2418e271bea377420b8297136224b4039873f0ffa43a46fd874d095a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c33f8f5a8bc7037401c9286850f008c7a282871ec607ec75492f50bc52ac62128f60850f0a1cc07438d9e8a0c5e0b28f5c850f07ec7548f4502c6479a0fed3cd242507ee01181af01be032c06e8dd31bae375412291e12e7e41fc306801d03ce07f40fd94231e9a3d248ec80831eae056c1fe81551e8a4c7c0e781c91ea63d1c9e68357066a484c55887550eba068ca7d85af23d61f8c5648acb04c60fa426f8287071a0c5a98fc02301ba4784065801d23b2037ca1181550a55008e06580dd00463d14b4b91e1003a38f671e91d88047032c06e91e1003a07c4011815b23b24e647544023ae7e3d3404780dd23c20074122805f01965a5c04183fd3022189421580231ec63d747ad8f530586123407b85bf263e5de2c08c0dd23c20074065969701060ff4b9f8f4d011e07c47a482450c1a06bc7ab98111ec2095c7a7867f1eb603dc24483eb1d621f7c160916f1ea6484c0e393ccb02303748f081fd1efe0912b4bcf6130263aa293bc1cb2d2d479e75481af03e23d2401c939923ce3d4c0e581c71e8a4f340779276a3cf07e47a682c106ba3aa40f89399011e3d2401c805d035e03bc8f298111ebe3d840e691e71e89604624a8deb1ead4e667a482591ec1075e06580dd02b64bd475491d9003a075c114d1e11e95075e7ae92f51d5205947a281c51e8e02340ad80cb23b2012c7a481af058a07a47b0824d2732075c1145399a5ea3aa40ad80cb1eba05947a281c51e8e0b147b08061011a021c1fe81af0c263d5c2158f5b01ee498a9aec8230fbd4bd60b68f5c8bc7199406580dd23c25cfc12281f11e9a3d2404782c325ea4e642f18ea8a5eb03748f081fd048a199406f92f528463dfa97acf6123cf3aa406e981925ea479c7b18ea901de3d4c0d780dd00ba46d47a480392b864784b9f80710c4a079c7a687350e723d5c16094af0f1612547af81c913623d1a8eed1dd1e8d4bd68f38f6301ba3d3c92bcea904b63d4c1bf82bb01de41fc7a4803924ae09fc7a69133048e3d5c306865126ba3d628f3cea901de3d4c06e91e71e9e096c861879d20fe1ce4bab8f48a3cf3aa407798111e8e072497a80dd23ce606612c9286a3cf3d7c24c91b51e92479cc0bd73f011e3d32c0ac67f1e9d604697a81af1d520234c088f570c1e125c20887253027603c12c81f11e9160460a2818303a2375452a980f81ba478297ac0dd05863d340fc91e09ceb01ac46380e327a60ad416c82cf1e9a3d2c7a781ed1cea08e43c387c725e916661638253090a12a424e84a30cde3d7c7ad8f59084603cc74e85990971008e6ea86250c4e3d8c2f18f6123563aa401185191e89008e0f88f49007209640fc8f4d0586023c16c802900464e640718485095212747af8f5b0382108cc05c0f324d14e660e7980b1ebd178e0fc81f105b2178c00e8083301e3d5c2148f610c12278c9cc82f7281d603e2f183e11efd6026261928484970b0c7b182b71e9e3a9c125544ba8961834ae1544b816a60247a791b528963d22c04c2b7300f5cfc7a6580589061ff43ae57bba6fe0964bd1d1b51e915e5e2439773870e10faa43c4890fee480ca4352c99eaa0e14964575988565dc48a157398c16503a95dc3fd083a0fec1c78f549ceb231c30986111eae4aec7b1484d9ec6123407c860d056a03841fa884d1e8a017c0df97251e960b4c7a68e7528015c960df805f0632494490291ed242e003c11e52518012002c928484d87ee213218dc60d07fa0fd47ab806306353a9e3128f571ec2039406780cb019a031c7538ea9020655a47ad8f4f056e09fc12b82ed0f461ff42418f5c9d4f18947ab8f6101ca00e4208825900ea1cd439e8ea70f423d3c15b910184fe0bb2753c1051eb63a9c244848d1eae18947b14ea7820a3d6c01c860d1d4e44047ab4ea781ca017404786251ec60b0c8f3882f1e8a06dc7534e49820a3d6c244848b1d4e3d5a125c1011d5204147ad80e5019a092c7a597251c920902b92c0e502023aa40828f5b04963d2c06697391eae5c94120573982023aa40828f5b01ca4f7ab92c0e502023aa401781630366017406783fb07fa3ffc39c94af2d5f59147a94e499baa12242458f5714aa3d7a125c08f02c606cc15f824b23ce446c245848d1ea639247af56a782b6058c0ac8f44ad073d740bc85bf0a3a3d7c24581b70b4159fe15b827f2546491a7d2c2e101ca12bc1fe81072ce201f47a28fa52e7e3d1c7a5808d0362018415c8ea724c7122c931567987fa03947ad81031d523d747b0816d2ed159c60808f4f23fa3d8412882571e9646dc7a451fd82063d6c080807d1eba05942df89ff1bdf1c7c3454217858e040c8fe8def1eae127410b96710ef718447b0421780ca1dfc3c191eb0ef645bc0a692130632000c08793cd1ea6025494e81c727a63d240718f4d059e085c7a75671a90a4a747a44defa3fa040c1638615092e59c49fd8e3b07da3d647aa8383093611ac0268deeace31f7c3f0916f2386484c959c00f047147f61fe842b085a3d5c7aa8385092e38ec8fe87df001e4acaaf8c0651e8a06cc83191451eaa59c42158f611eae14ac1288e3b1e9e1f7c98495f0ace3040c94e8f49049a3d82af8d16f2eb23d4aaeec7f70fe61d5cb57556980ca040407154c7836a0aec41754af811e0b04902528d85720afc7a7928d1e9951b63098f60a897096401c935ca88f) (q (ReplayFast.packedGroup 6 0x4a7624682c924093af61278ebca4470f9c8f9d20322231fdc8744fa5904e1f8c7aa8ea12e223d5a750c3fd0b7e03dc1138f5f091606dc742c4b308a644ec8a6422787fa16fc07b84af1ec210dc9a584bb091a114c7b1914d1d0a194498c85611e923d340258dd50a36459485782271e9609f412881ed24153a6e07b84af1eb22aa424384b29d0b12bc03582e11ec2231c74d8ea11d093a6e7b08257118e081403582e10852278c74d8f53260e3e94b9c4e9b8b7e03dc1bf90c30f3e1ddc7648e9a9d0b12bc1708ea9020e09540b693071d0a44428f3c4ab00460b448319568a27715342cf504385ba40d6011837aa01b0b449114fef81de05b40394fa99eba040c24f81d71eae01940118f61118e10340718fa91e9e03d47f7913b05b60b5c7a98f4b1e9a0dfc14386130efa485c3ce97429fdf3d3c7b081031eae3d8c8a2929d1e92095c9644fa980ca127c08180231ec2231c0718f57250a0b447a58fef0c5a0a1c57849b190560f920ebcf6103ae0e5c7ac838f1eaa0e0c4d88f5b08fa2aa42438f5b082a03dc7ae85bf1a3a12cc3fb87d51f523d248a88dee9363075c081977083af12a4b54851d1eba3d140eb8f4b0c4a3d8c7b088c7159612d44d88f5a896b123425a4acb80460ad415e8aca93633d8446380650046040c8a2929d2e1e4a14afd89e3281d12d60d9805f01ee16fc20f95dd0971075e7b089b103ae3d6c2548023118e0a1c25a82b505722b2eab48f4e896b5aa4306851d1e8a06cc25a8f5301ee3ad4a5d92409363075c7ad851d1e8a06ccb54860d091a3d8c7b08287096a15c68558f52896b0c648068c92850f09341288f4922a23d3a0ebc4a90a3a3d140d996a90c1a0194011810303ae3d8c89d8f611ea6231c18c80e3029a0b5c3ad8f4d042f470c81841d79e8a06ccaf882168047075c754802307fa0a1c7ad80cb1eba5fbc2098f5483af008c1438f5b01bb108c7b040239eba008c7a582871eb603742458f5f039e3d4c0e68f4503924f340eb8f57090e3d6407b85bf02ca4d0c3ae87fd0976114c25a40dd850e3d6c0d780dd1ea6072c0e381cf1e8a4f347af831724261d7411ac7fd21d103761438f5b01ee037411a80231e9601840d782c50ae23d140e692631ebd15c60118f4b050e3d6c07b82c52e4908d61438f5b01ee008c7a5808d01763d1c0e281c71e8a5c947a9423184a63d8206ec60d03ae3d5c1438f5b00463d2c06e8ea9046210a47b08f551eba18442df8f630bc6075c7ab82871eb6008c7a58061035e08d42b8929b105e208c3f984b308a645342a685af0b3e3d7a2b8c0231e960afc1ccc6511e9908d61438f5b1eb22aa41c38629096508c60eb8f57050e3d6c0118f4b01be032c1fd89ed003e0e3c1cc8f5908fa020404893e102b605547a291f31ea6071c0e78f470ae23d7c2a88d1a81bb26c40118f4b058a08d41188f532086479c06e49b180463d2c7ae92f51ec2094c56580011361178e04780911e9a19447ac41d78bc6075a0fec3ff25fd075e1438f5b03fa3d140e68f5f0b763d742e481d7080e055452d45e3850e3d6c0fe8f45038a3d1c04681af00463d2c03080f703963d4c16281cd1ebe0ff493141d783fa3d140e68f5f03963d4c1438f5b0912075a178c7f7097107f67ae82871eb603dcc0281fc850f008c7a580cb050e3aa47b085e31e9e0bc41268f511e924a7498b8f5d206a3d143ef916f03f90bc67ae931f0eba5a5c7a281fd82ca008c7a5885503fa0bc2b4bc5e31e9e0a1c7548f512e6a3d840118f4b0196072c98b81731ea63d248ec82c503d2007cb4b8238ae6b3d743c3931f8fc640d47b082871d52008c7a580cb228a020c98f801f2d2d4c7e1438ea90bc63d3c3f1903522a221147b08f5513c6106432450359ec20a1c75480231e960ff4215842d1eae3d5430990348bc73d841438ea900463d2c0d78251057203d498f83fd085610b47ab8f550c260e14b9a92db0bc55a5e306861322863d5a98fc0231e963d8412882871d52032c8a2929d1eaa278c3058aef08323d72315d16f02910a1e7b080ef050e008c7a58253035e18ac7ab861308225cd41628f53208607f48f3d1c700f118ae97a862aa087072c9ee462b8c563d6404882871eba2b2e0118f4b04a6410c7af842500f21cd439c8753221607f47a9462b80463d2c1298287035e18ac1fe84271eaa00ec5658f6313620ae4c0a49b1a5ea008c7a58061035e47940468f47038a071c4d84acb84a60b1c711462b872e008c7a5825301be27b48b9860d15963d5401d841d00ea1cd48ed877d1e9a177c328862a959727b423596132766177cbf5428780463d2c12980b715963d8c8218f5f092a12447ab8f59050e0ff433889ec850f2b2c7b180b7050e1cd48eed2f500f1410e0118f4b035e07340e78f4520863d4a565c0b70186008c7a581af09323d7c0e681cf13633a647a945e38186008c7a58613092a08ec7af81cd039e3d14178c3191ea50a1e3a9878b016e008c7a581af05e23d4c1438f5f039a410c7a242f18396071c7a293cd02910a1e05b80c300463d2c0d784911eb23a640e28f470ca23d340f689b083fb06bc0e581c703fa3d120fdc2bd05e103760e581c723ba3d12011c02303f63aa2011d2f50bc60a1c077805d039a3d7c0e58f53004606bc06e80710e7a1ce43d091e12e7e07c47a68f490f3652bc7a784990916) (ReplayFast.packedGroup 6 0x4747a280c30212121425484a3093a3d7c7ac8f5b0382024407b838d2399001608e8f450186042400284850952128c24e8f5f1eb23d6c0e0809101ee47b2002c01b097a00147ad80dd29ba3aa206ec0dd1e9e03d408e8f5d27ba189c8b7873b1ec21094bb440dd800a3d6c01684bd07f60084011810525125e0a002c02d097a0fec306811d1e8a030c07b861f1ebe3d743c78ea90ec6189c9ee84211e9e1d6c8b780dd23861cec7a58073000a08f23c7c16503ad1d8e7ae811d0c4e45bc9ee84210e761e3a30fc0f7005a12f41fd860d09e204747a280c3021237540e0848b23da02349288f471e96047c30f44bd823a0ff425e916f0e761f0c75487631e9603747a793dd0f1f03d4bb48f608ecb109c9ee8f6124a63d52392c48d0eca3d8a06ec02b0046037416687248ec71f0c75484bd22de1cec3ad91c307fa030c3c787631e9e02dc06e47c3897a1d743fe83fd085610a47ad8f551eba16fc74d8fa51e9e03748f394468ec70ff406182310ec601d23c7c24f1d7a1d8e0028236897b04747a281b30979189e08e8f4502124f740a544bd823a3d14084814e81bb04747a2805f0186042401680dd05a20b3416782cb1ec63d2c7a98f4d037e023c900920501ee3d6c25e8f610c2240c48e1842b0eb63aa49ee9342897b0fec3069345028f1d6481840dd823a3d1406181090042009c01180e310f255a40728f5b1d52058c0d9814723de45bc000873b01b9048e0918f4f097a189c7a54725a62e4f547b14627859a187225ec11d1e8a0c640f681bf01860424900878f04d1048e0918f470242047c0158dd5097a3a447a544bd823a3d140df80c3021207b418c92010f1e1f0c923836f05ce4a3c3c1916f2689048e08e835d04c2060c0918f4b247e4892091c0c3023a3d140df805f04c2060c0919401104a00ac8578f63045a1834335422d8056090a091c02b215e3d8c24c8f5f0cae1acc8c0411d818604246ea8119023604747a3808d097a391c0918f6305a20b7416b82db1e9e3d4c7a68f4b01ea0cd4030822d1eae14747af8aeb1eb243f424891d4845b12f40918f6305b63d2c11682d71e9a07b4061801b019a0b447a7862728da08e2313c24f1c7a3aa2116c4bd02463d8c16d8f4b02323d1c16e8f5305ae3d3419a81ed01861d8a091c4bd02463d3c16582cd1e9a3d2c392877f045a18343be8e4504623aa2116c7250efe12f40918f4f059a3d2c03081191e8e0b2c7a681ed1c8e023406186270e92393c7ab822d1c8a4a360778ea89c9f12f40918f4f059a3d2c08c8f47059e3d4c1658f4d066a046c1ab91811ebe3d843888611199d1c9608c8f47097a048c7a782cf1ea60b2c7a68335059a3d2c0f680c30e49048e08e811b005637547278f4b02463d5c748c61f0485048e7278f4b01ea3a44754911302323d1c08d811d018600ac0918242a227096c7b04e91897a033400d8e3c9c9f48fc72384bd02323d1c04680c31c9e3d7c24c877b00c203d491787a11d6a3d3416a8e90a1f33d8476fc4251eb9393e313806101ea391c25e81191e8e0234061922f0f42470c7278e91a1863d4a727c2d51e9a07b41168e4e9c8f046472344bd804612f43f4c37b1ea51e7e3278f608ec71dfc392d1eb04d1193e011825104a63d3cab48ea8897b12f439285a302323d1c30e8f4b023604743cf80611baa147c35b864f1d211c9625e85a302323d1c04680c3037618747a58061023604743cf87510fd21c943b181091baa3d7c76f8f590aa243f419a8f4d0c9e1adc22083890a423d5a76fcf4700c21944748d1131e991e7e6ea879f1ebe12542488f571eb22bae3268aea8f3f375428e8f570f3e123c7ac479f8c9a147c35b4725897a168c08c8f47037618747a58061011a047408d80c3005a008401380230e764a6c24280e30e4a3d7c3cf84891c9f14747ab479f805a046c08e84bd0e7604647a381bb011a030c30e8f4b00c2168c94d80270042008c24280e30e4a3d7c3cf8f5b252e040c7a792a91d511c966ea848b092a3d6c7ab8105267251fcb3c8f4e8b470084013802301ca03dc07184a11eb512f608c8f470c3a3d2c010802700463d8c25e80e501ee038c7ad849d093e126c7ab8f5f1eb215449fd935d0b4512f67b181191e8e06ec30e8f4b00c2023406187250c4e4a6c90288232406054c25e8f571c7643e47aa83fd2de2393a25ec1191e8e06ec0168021004e008c28e8f5f1eba1c442d191070a9a15447ad8f59265a12f48a647258db6047408d8dd50bbe1ada313c11b0232126424b8f5f23023d5a30fc61f0c4e1ada091cdd502463d8c24b860d011a3d842088e910e491d9601590ae8187030c15a861d80564782091c61d2dc1030e7a582bf1e9a0b147a99321069600b401380210036574c1638f630056375432780c31ebe13c49f3851f0245030e7a582bf1e9a0b1c7b186511eb20b147a9932106963d1c1988021251a3d6c06180bf021216ec2a890fd1dbe1d92990cf4b00460ad416283731ea54a361638f63004612849464de59d5210842db8de51e9e3d8407b93211ffe01e47a48253280a3d2a990c48b01ee4c826f2cea9084216dc24580f71ec25da4930934a955316dc6f24629891a12bc7ac8aa91d360e1c314531f836e498a2ccc611058e094c11c87870ffa1f1c2cc5317891a125c2498f5b1eae3d6404c8878a59303dc06ec0dd00e5))) (q (ReplayFast.packedGroup 6 0x6767a38331033a15342b28f59092649ec220438d800a430c7a98f5102e6487218dc2b909121024309934b0fee480c90b92f6844f0c6c0d982b900c23d8407a88c700ca107c9318f5f0f1e47f4214838d091a121c7b18f59260e089c7a997470ff50e3615c8061229d0c6e0d982b900c203d47b080bd1eba107c0b295dd2695003624481b302ca101c18d800d1d610c6e0b2840706350dce25382d12ad10d9e2df8f5c863706cc4d84317891212b47af93230b764d2a165cf571e960ae403180f7090a487c7b184a7095a3d647af809107124c8c0db91d683f33d3c07a824103e207e47a48f4d04ae4a42116cdd514aa090a10bc7350f16085c7a980cd27fe3d2439e87a1048e1e6c7a64217819a4ffc7a480230482091c0f3967f1e99053e01c8fee828f093c07a800500461ce4b53807882473d140df8e98824301b4946411d800a008c0ac40dd804601a4b878f4d0e7a1e8439a87e500ba231c071928505b60b647a78f631ea603d412d849326ce07ec1b38eea818716e41bf81e4816f041480640b39d5202cc05b98148167418c01180b305a24a5a05bc06901863d2a059cea91e9e030c7a580b71d5202cc0b192571ec102de75480c31e9602cc6ea80dd016e3e9c7ac848f1eae189452a8240816f008c05993cd1e8e4a8c05b40dd80464dba061c8770ae102de06090330a9a1d840a440b385b60b747a588771ea500160118027004200b408e8f45000a3d5c06e8f470166121424b8495091e12247b18f5f1eb23d6c2b284511f4e12fc2638f5d05b60b4416e81651e963d3c7a98fa910ee3aa2059c0b302463d8c2f180b71ebe048408e8f45018604240d98316824702dc7af80b3024203747a380051eae04747a280c30212006c01080270046048c7a792a11eb606cc9ef8ea92ad2040425291d91eb2056c04891cc824700147ab822d1e96185405b8f5f0166048408e8f45018648fc0d98122816708b47a580051eae04747a280c3028e02cc18d8f630c2a5c947a982cf05aa3d3c7a6923f243e1df47ad87870fc64fec71d8f59227e3d52059c0e1045a3d2c05b8f5f000a3d5c08e8f45021202cc07b80f51eb63d3c25a82d10596053c7b18f4d0eb6185410b431b845a3d2c08e8f450186042416e82d71ea63d340df83192529051e1168f4b016e3d7c06e8f47023a3d1406181090aca3d64048814706363d8c16e8f53037e49e218dc0dd1e8e02dc7af85651eb215341168f4b000a3d5c30a93fc828f038405b8f5f023a3d1408480b301ee03d47ad8f4f096a053c3aa87e7028d08b630e822d05a63d3404780c3059a3d3c07a811d1e8a017c16c8f53037e48143ab8109003647340a4815b1d520c6c042414781ba3d1c0028f570a9a159485a8f5882430084013802301ca03dc071849f1eb502de05b8f4b023a00142ca80dd1e8e0484015852d048502de08e8f45016e0c641f68f52816f0dcc7a780051eae0e347b18615028e04747a281c10186042405b925123d90fb61b98f4f000a3d5c1c68f630c2a40d40a3c11d1e8a042416582cf1e9a3d4c18c81472e110e362f183731e9e0b442d1811d1e8a0704061810923da0c648218f5286e704747a281c10186042407a83731ec6178c18bc31723990dce07a811d1e8a07040028f57018608fe30a923f0245075ea368123a6d25ccc1f640dd823a060cb7480052e3902de0028f57023a3d140848021004e008c07280f701c63d6c24f849b1ebe43fc7ac4005823a3d140d981231e96075c7548231005a009c010801b023a3d1400283191ea6030c06e860d016e075c754823f00460e347a783732ba621e47ad80f71d6a3d349b59394871b03741c6861b0c42030c05b860d03ae3aa408e8f45000a0c647a9823f005a006c01080270056008c6ea861e871b030c07a80b701ba18340eb8ea9049e3ad47a6811d1e8a001418c8f531ec63a7c04691c4847f0b3c16a8f4f1e9a03d41278eb48247075c75480b7000a04747a2805f005608fcb9f91e11ec23d3c7a682d901ea096c7a981bf024650041af87a12e85075e06e83f5071a0474016801b03ae020c067917309e2149a05bc11d1e8a12f47a98317016d12f606e8005023a3d1418c8f4b2e7e5e0a05bc0b71d52121406e811d1e8a008401184bd0c4f4f4cbc144bdace2040c0eb8f5b09163d7a1c6c11d071902de08e84bd27ba02da30fd3e706e512f624280270056008c25e80cd1ec2096c1298f4f250a3d2a25ed1e10c3d02de25e80b721f201e225ec0c1023a3d140849270896b04747a28021004e008c39240dd823a3d14084802d01ba0fec25a8f5b08563aa49ee84bd018202dc90991c70ec912f601680dd07f612d47ad842b1d52109c7aa803b023a4f747b083fd1e8a042401080270046189c7af81c1242612f48b780e501e21cec0718f4f00ee0b341298f4a8c4f12d47ad80dd000a04747a28021004e008c3138f4f0e4b4c240828f53250a0c647a54627805a03741fd84b51eb610ac754811d1e8a03d40d984bc896b04747a281b3005a037408e84b51d524f7407b83fb07fa3d140849213097a45bc39d872500f2187e1188f4a896b00b406e8f5d07f60ff408e8f450186042421483171ec23d540d985bf096a484c7b1875d23ce1ff44138f4f1d423a6a25ec02d01ba0fec1fe811d1e8a030c08484bd242647348b78001127512f608e93dc81bb) (q (ReplayFast.packedGroup 6 0x108c05b8e7f1ec612b42538f5f1eb247cc93940b79e9e02dc7b04033806607047a240d988164dfa05bc0b70c1a089c05b88c7004618443098f631eae0b4495c40b7816e047406c9034823b021c75480691e96094c03381211ea60b1409140b7810e3aa405b825304b25e8c7a540b7816e3d8c0438ea9004606f47a5811d25123d34946877d23b61cd48ee80871dbe3aa20dec1bd118e021c7548023250a0fe47ab91b51e9204840f441bd837a089e82d8f4a83d3021c75484110072121419241bd816e3d8c0438ea900460b1c08e92891e9a4a343be91db0e6a06f47ab8497033906f60438ea92576021c8ee8ea8823b0b1c46380871d52008c0708485023a06747ab88790952128c7ad8f5f1eb2108c74e8599037a070c0f68f471ea63d341a593eb03d23d220cec4110e410476043928c816f231c01182d101c6008c46380b71eb6021c75484a71eb212ac7ab92730fc61cfc9018091095a3d7c242842301ee0b4408e8f4b2f76021c75480392f450476011910b0fd1021e01180651ec2231c0438f63044e08ec08e8f4f05a219dc071411d8476089c306811d1eae021c7b18f61118e0194011819d1eb612848a280e31eaa0b6c16b8403070a3d2c7a6825125b61df20cec23b044e183408e8f57010e3d8c7b088c700ca008c2448409033a0b6c07184a7062e3d643fb83892fb908ee1138f6102023d3c0818f5b023a3d5c20484890c1a0d9c739934a844f04747ab8f61118e089c7a5823b019a033c08081030c9e3d3c7ad8367063508ee08e8f571ec2089c7a58613010e3d8c4638065004606747a780b705a20dcc7ad80e31eb2122420484ad0712488c7af419d9e9604740438f631ec2231c0328023033a038c25082cb1eb506767b08251023a3d5c30980871ec60b5c16e8f4d1ea606743be4227810e570c7b1411d9ec2021c7b191e71e9e04741138f4904ae08ec3fd87a1047b430cb574227844e3d840438f6323ce3d3c08e81031eb6033407a804b27fe3d2c03082b904a208ec3fd87a121860e347a98f45036659c44f680851eb2056c24395dc8477089c7b080871ec6479c7a7811d02063d6c07a84ab04760fec1fe91fd21d23bc2113cf61010e3d8c8f38f4f023a040c7ad80f5118e0194002860d0c4a3d2c15c8251044e1e743d192170ffa08e40f381e91e92012c018823b871e0e5c7aa8f59082a390a113c0871ec6479c7a78f610c4a3d2c128811d02063d6c1c68f451eba16fc113411d810e3d8c8f38f4f09563d8446380650046038c15a82db05ae0b747a58f4d1ea609440f6811d0c1a08e40ced2170f3a430a08ec0871ec60b747a981b505ae3d3404791e71e9e3d8416d8f4b04a2018415a80f5023a3d6c861879d0f32485c417928f09160c6477840879ec2231c0328005010e1834308860f1e963d5c08e8f5b01ee123411d8f49009607c49ff8031019a0e0c1c78397033a3d547ac83fd125908ee7b080870c1e3d5c3088f4b0c1a08ec0669407048108ee7b080870c1a183c7ab811d1eb6123407b86111e96091c7a682c3118e008c0ce83fd08523d547ae85bf097218a43fd84a30f424a147a782572201067604193a3066504760819758810f3d8408e819d1eb645147ae823d1e96021c7a4824d2ed9021e0ce8f5b023a3d5c24b8f61228a3d54201838507ce1f848e18087047a3d2c163823b0206231c03280231f7a3d3c13f8f4d0efa39147a283191ea60b3c26180e28477040c7b08065004608ec81882511e9a3d3c13fc4c3251108f611e82471e9a3d8482d90571e9e0ab47a4825704fe2a5211ec11d1ec219944638065000a18b411e804b03e200c42f08f7e847b199408e862d010e06747ad91450206019401195fb047a130cb874287857a481211ecf61033a3d6c8a289e3010e040c46380233012503a043c19d1eb63d8408e8f57228a3d542018f5d092e0e141f387df1046040c043815b1f523d7c0db85b90b421c447a98f51263614aa0cecf5d023a3d5c7b0840901ee125c7398482823b3d8408e80cf093a128c7ad8f59033a3d3c11e83f322a25fbc7aa847d27c257ec4f184151a3d08f6332811d093a3d6c0ce84a91ebe16ec2518f591ba6375c11e86650d061c0c23f8d071b56358c388858708ae44f211ec71f0d05067608e849d2a8d04767b088c700ca001408e819d1e9e094412b8f4b1e92012c0f88031071e0e6cba0419d823a3d844638acb00ca008c08092892ad24a147a682cf1e96023c0f68e451ea601841438f45036a10ac18c8f5b047a03dc90b929c823b3d844638023023a3d2c0ce8f4f02024a120cec11d1e96508c0ce8f5f2a8e040c215808702b63ea20cecf61118e2b2c0ce91e31ea5067624c8711218619bc3f28798823b3d844638acb023a3d7c0db836f1ea60dc47a780f5033a430a1b8c11d1ebe0dbc7a9871109323d844638acb00ca008c08092891e9a1df43c387c70cdd0dbe24c8f61118e008c7b68f4f059e55a208ecfe91ec2231c565811d1e9e03d40ce838d1e8a3c942468f5b1eba10ac3c7419d80c23d844638065000a1e743cc921726ce08e4a428f5903ce3d241cb804b006104767b088c7159601940118101251255a47a682cf1ea6067418c8f511e8a05cc08e419d8efa1e0c3e2877f0fce0404002802306de0fb48d9819d06e10fb63be877f23d607b41b0826886df0014011878106de) (ReplayFast.packedGroup 6 0x4c05b8f4b20b61b6c06140b78066004c0698f570a3a3d7c0db81051eb6122c7ae85bf010e3aa42109015016e039402e811d028e0fd45768c471312048a0a3cb1318ea0a44091c22f105d04760198013020a3d6c0698f571eba14747af80870c1a3792069c0b70fb200cc00981051eb6021c754840b091251b41f540c3816e1f640198013020a3d6c06680871d52375482d860d28f214647ab8e4924d502de7ae8033010e3aa400980b71e961cd40828f5b0842053cbd140b78e6a021c75482310066004c0828f5b01ca021c7548f5d084205b403c40139eba021c7548ab1010e3aa47a780b71e96051c3ba80131eae14747af8f5d1e9e021c754803301ca05b40db85b903ca0dfcb5740139e9e02dc7a582b9010e3aa412780c30e6a1f648ed8e5d28da08e400983e88187021c7548f4f016e3d2c127803301ca0014011815902b6396403c40b7800a008c0ac8033019a375405b8f570a321484a3c40b782b63d3c01980e5019a021c75480b70e6a5d5c94340b782b63d3c01980e5019a021c75487d91ea2394c83f970d1e923d6412a9757042e18341f584971ec63a9c1cc4033816e03d408e8f5703ae030c25480331ebd030e0de8f5303ae030c08e8f5700d6021c75480b701a63d2c127802302463d140dc81c11e8e3d7c04a9307033a3d8a091c1231eb6030c08e8f5701a63d2c05b80871d5214747ae8f5f084216dc0a387f7269506f60eb811d037a3d5a0ebc1231eb6030c08e8f5700d602dc0698f4b0572021c754824f01ea001401181f91e9a025c0f48f550076105c0eb92690e6a1cf4048800b23b620743d08f59046e128c9e980e31ea60b5c18c8f631e8a44340ac83652d0507a60fc8f4d012e048c7ad80c3023a3d5c03580b701a63d2c15c80871d5203d402e8023071e07a490280911eb2128c9e980e31ea60b5c7b1884d01a63d2c3bd829083d307e47a6809702463d6c08e8f5700d602dc01181e903f60fec9e980e31ea60b5c42641fb81c2008c3f480b701a63d2c15c80f5010e3aa402e80c3023a3d5c2518f5901221d4441384a91ebe048c7ad84ab1ec61c448838f5c83f3048c7ad80c3023a3d5c05b80d31e960ae40438ea9049e03d402e8023011e07b475a9401240a18343c888250e72075c7aa838f03d251fc1fd8f6301c246fc134866d06c24b3c7a941e9810e3aa405b80d31e960ff40a341d78076105c9bf4123818604747ab806b016e034c7a582b9010e3aa412780f500ba008c24e81231ec2231c07182d71e9a023c0eb92051d6a1ce43069355228e3d520ebc123023a3d5c035849d00463d8446380e305ba075a091cf6102463d640488f63023a3d5c24e80c3016e034c7a582b9010e3aa412780f500ba008c3088e751ea6075c3a7936723d20d943cc81fa83af3d4c0dec1bf03863bc2091cf63018604747ab80b701a63d2c15c80871d52093c07a81bd1ea6075c4f683fd1ec2048c711851d03863d7a0ebc60d01a604747ab80b71ec606f47a980c31e960ae40438ea9049e03d4b928f450a3a3d747af81c31ec2109471141bd823a3d5c24e80c3010e3aa405b80d31e96093c011819d9cea3d82061c11d1eae01ac05b80d31e960ae40438ea9049e03d401184850186048c9ee8f5327a63d340ce8f5b037a075c7b191471eaa00ec03887351ec2476c308877c833b06747af80b701a63d2c15c80f5010e3aa412780c302463d4c08e8f5700d612342438f631eb2026498341d7804604747ab806b090a02dc0698f4b057203d40438ea9049e030c09186271ea506f60ce8f5f016e034c7a582b901ea021c754824f0186048c7a9811d1eae01ac898419d816e034c7a582b901ea021c754824f0186048c7a9811d1eae01ac011848b093212447ad8f631eb20b748fa40c3800a008c0ac80c1023a3d5c0438ea9016e034c7a580f502b614747ae8f5f091612647ad8f631ec2418c21292ad028e3d4c3ba80c2823b0674060811c833b021c75480b701ea034c7a582b9049e51b40ce8f60823b06f403381d7091e04747ac41d7816e034c7a582b9010e3aa412780f503ad047608e8f5b010e3aa401191f51c9602dc0698f4b0572021c754824f01ea424c7b18f6105ae184c7a6877d0f0e476c3f1873507d2001c75e41bd87c202dc0698f4b0572021c754824f01ea3d140de860d03d23d8c7b088c70822067424a8f5f03f23d4c98394e11e1107e6127831919261e0c8ed916f0e6a4d140018ebc83d302dc0698f4b057203d40f441bd816e034c7a582b901ea06f47b181e9892e08fa0decf45023a3d6c05b80d31e96021c754824f1ec2184c2088291207247c4059c0b31ebd047605b80d31e960ae40438ea9049e03d4205848928da1c82069c11d05a63d3405b80f5010e3aa47b0825b01a64a447a440d3816e04747b080871d52096c16c8f5300d200140f880d32e323d54090d35501bb5d1c39e40d383e202dc0438ea9023a0b4c16d82b501c2034c03480051eb203749aa8f5500b200c41ca865c823b01a4011811d1eb647d47ac81bd02423d5a0dec11d1eb601a4011849d0379048608e8f5b00d2008c0908f5f093e06f683180e2824304747ad80691ec202dc07a80871d52008c46380e309423d8c30782bd0e5600ce0198f50823b01a405b82e100463d8446380e303f23d8405b84af05c204747ab86250d0d047630680871d52)))) (q (q (ReplayFast.packedGroup 6 0x4b942d7871f0f4521766948d8919ea36146588d8706c221723becbb9196232fc4678cc88eb35d2c19b92c10eb21df2724c36b28ed391e2b8856e9c8b0dac42d4e43826a04dc0184e3d8b1e172a091c2c50245003607b800c90ab059442a448381ee120a71dc6c729f5111622297489c470d64bc24de58c865eb26ebc08f2f29375607897689ba716149c04d63849e4fda683c48f29792dc622a979683fb12240fe45c38b863f2a0fbc1f716e1324e073974c95d705bc8fb4acb806a5dea0b0c1611df52ac6034970e952b162c9c44a7189ca5e2a52ac0ff2f71153e37a854e94675aac7ed4a1f80ca5be2509d4cd2c29278e8d496728dd71c6c37549dd8d824de234bc6bf0d2d119e32f8466936316144ee49898cc2420249dc58d2d4524be2c89440923b15dca0948cf8b0a54d2461c64129ed226e21392e490ef139448e819690eb01548d0484d827204f402b959e8fe3014c1c8847107b10a6e201829a85b352c4865424585b209123f4c38f23bd1f9636a89d88fc30d34a7e95d2879304dc1e4850e8f8b0edc28547c38d764b823d4c6bd0c6e175432f91691dad0c6e363831a8f4716242e5479fa42214a23b0c761048e0d3a282c1330a091e760c48da08f371b6c2944795826633ea14ac09d0b0e1e5414a47918d7a1afc694478f8d861b6482586b68f1b198cbdf4787878618123c1c08f24351e069b2901e8eff4ee499b477b8a520444b24420384f2080a3b2c48d26bd1d8e7fc81631de51d8616c82408eb70624ba5474f8d9e1cae35d923c8e4b08442fd47218dea0c0c42c471189da4e422fdc6c110ae1bfc41b87af0bf519de51e9793147117ee71685fa8cdf053c358972e8cbb14fc9c7465391021e9c3dd922b033e5b1a327d303191118b6a14938e8c57221c8cd462989ce5892313d2ab0cb5189642883288c4715fcad7462182c6059475b461f89124f7a30ec67d0e19178e17e892e8bc3139c224979f0a21051e2ec814f0c1643ec028829f028d168e31a86cd241916868d488810f762054b1b83388b333f847e88fbb1d9621dc7e44571832a066c0e485688a5b124cbb944f1805600bcaf9939f07b512f625e812f0266287a25eca71025a2fda25ac58523f112862ec86070c0a0164927449d892a16e41f28a130a8512161af836b19c10cd607a837f066a1e3223ec4910b72167a22bc0911dd111060f6931304c50fce39386950bf10fb61ac82732f92540a1f4d79d23810f9e02790a88733013c055438dabde32121b9c65b0562129ca3e424d8422093418a43718bce053a1b7d61d0bf50d9e37a95b0866709cc1ac82b0864b1c7c89a431b8e3e4dc218bc6c122790b2ebbf9783229a194a143c671118509fe33a92fc84af1a5489b424da86617f2125c211161d08fe382870b2f6508f636586cf18e108ee0168f82846f04bc0968bf084635a1432b422fa74a5d7432a422d85f65bd2114c4e529bd089e33187f0842f198c04e858710e907ee8cc885a83f31ea4ae541e984f2515498c41d7a7524d1a0dfd14522fe1a2a0dec2730cb5067601885e704f2053e224865a828f02a407f918a81a716142c08d8081871bcc35f960e8167044c0cb408781ea0a1a019cff103423d9a011c89b14660d941b58a34802703dc994400581663d2c0098f45000a00cc01191b51e92092cc03402381663d2c0438ea9000a3d3c15e82b700463d8c7a68f571ec2091ca2586230ca63d62059c005058a3d4c01980cd2069008e00282b71e9a0af47b182b922663d2a002c00500463d3c0438ea9049e030c7a54005800a021c0118033020e02cc7ac81471eae004c7a28ea9029e3d2c06987350ea6476c26b89ed0c1a4acc0a440b380263d140438493092202ca069c14f1e96004c7a280871d52058c0118033020e3d3c00281471eae039403880d300063d548a3860d0c565bea0a7c033019a4a1c0098f45010e3aa40b180231e9e00cc07297570e7a1e840118f4f047a00ca061c0231e9e00140438ea901863a22011c0050182004c7a2803301ca033c06680c7010e3aa40118105262e3d6c7b1848b029e058c7af8f4b21563d4c3cf911a829f051c7ab848b091a3d7c7b186250459051e0098f45010e122424b84951eb602ce0598f62818707c401980cd010e3aa412080c322263d3a061c033019a008c08293171eb63d8c24486251ead001600280c31e96051c0438ea9236e4e620a3c14702b60c9c7a840c38026021c75493dd0186051e0028147011e0234920414780263d1401981b301ca021c754805d119d030e01980cf019a031c3cf400580263d1401980e5010e3aa47a981bf02c600147a58231223500160028f4f1ea6021c75491b51e9200e401980131e8a058c0828f5b037e039402e973f1e9a52bc39c92c8800b021c7549113006603940438ea900ba004c7a28f53037e030c90292170eae00147a583190246003c9a24005810e3aa400280391e9207c4019811d819a4782002c0131e8a3d4c0df80871d52017401980e50186001401196a723c9034e0438ea90076034a061cf5300263d1401980cd011e00040058f4d01863d240f9811d01a61cd48ed812320fe3d2a091c319046d047601980cd010e3aa4127822881a700cc07280871d52001401196a700e1030e0098f451ea6021c7548255302e3d2c18c88ac8027021c75492f5002502de2dd85a08027) (q (ReplayFast.packedGroup 6 0x315496987af14d221a466895ed224931560f08cae947307845db4a338e161bf43828c8919162ebc222813329464adc8aa95e1286d075e26383f906b21c2c1ba808507ea1c140eb8a3906d628cc22294a3256e3152519c36b19c62f0c51981330b2a07ee0fd922a8a4b14942b44c558652578485d4a398e161bf43828cef088a2f443ca8cfb29464adc68b95ed286d075e26383f906b21c2c1ba808507ea0d7c0eb8a330b2a16943298a39256e528caf697028ca70c0c32990ac94674e1c0c1912910da456cacd41d7898e0d7c1fc83f503c2075c5f385a51465075e1fa870b06b231541fc94a3098e02142768705088a4adc4e98c0b2272075a62acc0d276a2fba263c3f906b202141fa84c718aa385e0f08b9a98ab0d641fa808507f2131c62a85b30dfa385c619813329464adc61e95df286d385e1ac83f5010a0fe40f084c698ab078461844c78e161c1462a870b0e0a11145d294a318be04cc37e8c77286e4adcaef4445888a4d042d285c7098e14926c2c48723d9274e369835903061c2c22284ed0e0a0dac43587c1110e216c38a85950cca15a4aa7852487f3274c221870b09da3cbc38885a50b5e15c43ee83f893a70d641fa808513a633bc51ccd5517de32ac62e813305f60c443d2920f12fa060c0f08fb91acd274e1fa808506b21c2c4e98c3119c62f0c64482fb02660dac18887a52256483c42d886b0b2a54624e9c70507ea1c2c51c89d303c23156b6c8c5493a70fd438583590da60d946c28bb30606274c2ca9387030644a4b63915b0f8253a472749d3a15a07844408be70f76274c7dc4d8586ca09f417d8a692a860c442f98d850b2a42b444187b512d9361604283f509da1c2c1ac93872252149c8ad86d91c9e19941bb81331aa529a61b286d30e0a1e943d3912b0f921c54919838094730784b6c8d60942b0784639496d85f6550c9dd949723120c4478280f5049219de15c91fe87f31c14345868509a209fa042c0850e160d6422484ed2f3e535a042c3590e1625b423281250e0a5b6499583b710a202141fa86771c2e0fd41ac951d07f232240f08ca687f30fd4a8b83f919d221360f08d6087f348ac3d788692a221e9489583f50bce09c432b83f90cca17cc42697831ae12136365871528e20dac618467788ca04942a6884d2f02044c2ca951d0cee28545e14677ae621b2c33b8a3924560bf43d2912b2982339cb2d8a48947328e429f8ca68cef5cc43658677121e076c653496d810a0d6438595a512d928565f381e3142925b627683e91c8e5d14288479f8db21e7c8d643f985fa469c4f386cf18b9021638587052b3e0efc04295991c2d0b1616282c120b90216382870b2fc6567c1e683d310a20fd423296d9109a044419583f9010a3b4a33bca4914d219dc4b68a6687f329240f08a6487eb1c2c38283f507f25664b728e171b0a567a70bc4ed1e5e1db4b6c8e431c230324a4f4d8587ea0fe41e9870b2fc61c1423281392db204542ec90491c760a8c82b832728c6278e5128fc48a4b13b49c391290a4918ae123824105b6536a1fcd4a307ea0fe46c289e306b228cc31585a52bfd3616519862b0b4a44e24f1c3f907ea28cc31585ad09da1c2c79785a50ae216bc3ee8705287a1694af695e10b2a0d844f188810f4e1eec915819f2dfd18ae3158a3389da0d643858705270e44a48ad90490c0a0a8c8a4868a81af035ca6047a3900a0c4a1fcc35907ea114c1fc87050e1617643d185a50b5a16bc30382a32ff204c44f7c5711d8125b61b093468f471c2c1ac84ed270e44a429386db06520dd41ac91290c0e1814151821d20ae46c4295842914651e3e5db8bc9298230321fcc5d90c0e27044d043f58f1e0fd428e85ad0b4a15c4276870b1e5e16bc32f896d0fba0fe48e0859529461e8a432d2091a092176a9f8d888f4713b43858f2f0e0a1a2c342867104fe135c3d1477d9c22385a1fac77d0f1e16b4276870b1e5e16bc2d285710fba0fe48e0896d0e0a113c42e852907f619c4bc18689053a0a841fa485d8ae21f742ca865f0e0a1b6c36c851b0d0a1e8e22983d506b21c14332827f0ca21a2c08180ff055a0814b75886510ba2f6c6a288cf1a751df63c7862b8b5a13b43858f2f0b5e16942b887dd09da1c2c79787050d0a1c143d14571819252721fcc78f0b5e16b42d2859512da197c22984ed0e163cbc1ac870503063e9c0a191290ae200843ee903f0efa0fe46c28a6f0e0a59a4345810302f10fe632f83f9269227bc682977f06c25b6c6d187c10da218aa4f7c1e1275e21ac61c478f92da114c276870b06b24e1c2b491290a56456cb918527072e128c3c786db13de197c7298359225214ac38587051bd639742e58e589cbb197c153867f065205ec5378fd908c2001272cc52b25ba450c0bc8a6f1d7e3f12729c3592252456c727c7050cae0a6434249ef86b21c2c9c3912922b613b4b91852b0ad2128c3c791b1027a01244f7496d8e0a1c2c1ac84652db2114c27683e92b4a142c72585950b5a16bc4b64e4b8e160d6438293872f0244a4426852b085218940bf496d8cbe114c276870b06b2119409283e92b4a0fe44b68cbf1a0a301ca5183611b4a035c8d4496d89da1c2c797870503c225b43ee8d858d0a1e8e34584d704fd0fe632f95a887eb19c41fa81052d920aca1fad78304da114c1fc977f229a513c1fa806b01c6) (ReplayFast.packedGroup 6 0x40dc0318359025e08dc0c4888d033204f438587050ba25dbcb8282a105520a9c07f80e3056a40ec8119021202e03d402081eb0252074c09384568253018c0948a11142e075409584568253018c09981291496075422b4237846e29ac0998a1883af0d641ba830d0b5616a4385870507c61742097c12f03ae283a2ccc4590b8d0f8e1ac8085033204f4bb780932e0a0a8415482a701fe0f8c071859905b619622ccc599033e3fdc8179021202e408c80e815d049240422cccfc11fc23f0c7e68fd11f92092419a43e3827a0194034888b0b3104be096812f17690e3638587050b960e3404283590e161c1413e85ab0332174432982fd105229e40c483e31e7a04f472c8fc087c729e42bd96d7227e450452a903b1dc60f8cbb78f7500ae04e408481111fee05243aa874310e611748b3482983b204b468181891f8204f4272918f14e2450409c81111da1194e1ac8c9703b229122e3c4870e810e361c68bd08ae313948a4918e871b0764511430d8e161c142e541df861a04bc0968bf8810b1c143858359010a3ee489485a5268213b429385c70a561b6c26989ec810b15c40f08571117e1bc413e8359010a528c0ef838d0ca61aec36484ed0e1620a45d78b9b0b0251241b587171782119428585951c9520a637884ed0e1621f460d85812c7515c645f827d06b20214a5181df071a194c36d870b1c9e28ec6478c370ae2161c41489d319cd393e45f827d06b20214a5181df071a194c36d8c09176e2e94b658aa694771c2cb2e8f330de213b451d8cc1184a58ec2c38ca70a16537c1d18eab197d28ee2b881a924561e940d1971a917f09f41ac80852946077c1c686530db61b2445f8c0d198a36acb2e85712b1e4c0c6a0863b0352279a45fc3590e1613b404288bf071924feb628bbe917f28ec0f08c97187e160437a963a8ca756dc38595ef127e302c6618d0918ee59743298595270e1db40c18125117d24fe378870b127e07848aa858105fa56fc8b3493f83c22f3a1c6c1df0db61b24a518359010a09f41c6893e87eb2ebc4358b9a871b0fd49978e4f0de21c2c2c0886f241e078473987170b2a4e1c0c1838d2dfe48ec2988c8a9ce71bc4af78e052475393e0f08bcf1c9e14c45e2493f86b20214a5181df0d921b6c1fa86f1265e09f449f8c0b17922fcc6048bb7121a24445d28f330b0a5b2c38b97b1227a126415e81b703ba481a49fd4a306b202141fa86f12cba24fcbd28cae927f0d64b2e94a3010a0fd437897a503be528c1ac80850db60fd46c08d7f18be5b2c58041dfa9460d6404281df127e0fd673983f52b0528ee0f08bd087eb0fd46628a3b1b050fd61fa86f5271a555a72cc12d14e924fe1ac80850e16077c3b68125127e342c5e88c970b02523a49fd55506b20784662965d18f21bd4915835f22ce1e9490781a32e9521f62c0857185fa1bd4b1c846483bf1c2c27681df0ad6528c1ac808504fa15c443e893f03c216546058cc30ca631da49fcd0922aa2f3c36086f10b021c9c8c694d908c921f637894a3010a09f499780d30e4e463443e8e7f22a921f61ac80852946078499786f101a61c9c8c68d8118165bdc661478fa31a39fa2b8c70b09da077c2b58595010a1aec378878f10fa28cc4238881299a19942d785ad1e5e15c4222487d90fa1e3c38584ed03be15ac2d785ad0b2a02147978e590d761bc41ac8581108e2204a668665127e111272cd59310fa1e3c38581df010a396417e85810de202148b34e5989da15ac2ca858110fe36161b58b9a90fb1e3c5e48359191e0bf4378870b03be021441497a519e520a664784ed0ad61654232812517920bf461b831106d621f43d2478f8d761bc438584ed03be15ac2ca91c106b2021441481e10f1e220442384492b1520a641485810e1613b40ef856b0b2a3614a6082fd0b8222043d3819f06213616414870b09da077c2b5859506b25f5c2c38ca726063274799937729be32fa414c6bb0de21c2c27681df0ad616bc2d68595010a3cbc4238881299a15c46c241df86b20214276870b1e5e060c73a85950b5a16bc0a181950042396435d81df0de220a44238881299a3616332844490530d642c085851b0a20a42328cf29b0b11945f948298b821194beb45c1a982490cb6d41df86b239d40a181df0b0216142328d8283bf0d6473a81432946077c5df8cc508ca0fd20efce590d760d6473a85af032a04242b281430b2a44a40c194a3010a1bd4437920f1d362f448ba96ff058225fc68586bb108e20a42328dff0f2a542c7dd85c11fd606d40ef8d849d37555437a808506b20bf473a814308ca5e94aa54e59a94656dc1ac8e75028616540c194a3010a09f472c4e9986c21bc443787171d23483c34996c69cb31194378932f01a6211c393886f110246349078e591cfe3a261b096d32d8d39fe58c922b179d396672c8cc29ceb0d648948df29ce730646688d8f14771bd451d4e5d8b02329a4bec58119850e364be8c2b071a5bfa4bece5910d625f468b4e5983c24552729c35f2e95393e2c09162994b16046c144458e0a1112534c1e114211496276852494771614099941494671614aac44c7994a14c465344458fba1a121fccd67119e35521faccb7119e33420ebc133025a28ea042c08507ea0d64385870504fa0fe426381d7146611140f096d9194d11163858705088a528c95b8a3905f6))) (q (ReplayFast.packedGroup 6 0xd84310812527661702310cba3030a2eaa2e0c13318ca067c2e045c788721962022c6f518e22eb449e80450af6062417e922b22ce1e943d68813241e1dbc19c9373035a09840ec85cb004616542aa855709be10e422e97ff18ba29c49d98f3d026a196c1dd93b0808b04949d9804488770c0c3d387bb06225d2c0928189276610ea2d0c7bf0f82206444394ef0aa9151638285450042005ca50814100ce01940bc93da8a8b0ca42d0832906b20dd40338065276605f444585448b43019c032817f297d1516195949b00463f5222bc1651d7511060c48d790266300a21dcd7b02663012103c2070c090de68228a75025a2fea19ac26d0cb10a765da8535176108de016801f0281010600b802100ca010206dc35901b608dc1bc87050e16021438e93b3024a09f419a829d06221e943d7920f10d2110421d83110f5e21a43d288132472340c0c485cb0b2a155434889e68883325c91c915486f30bec17e8c1a853b08dc1ac8379053a0bec60d429d86b2021406d871d04fa0de48aa93b3024a08dc19a96d722ce0a7464886410cbe193c643437986b2021406d93b3024a1c7411b922b0f4a483c1bc843b9a02345c0c495ef2dfd0de6385829d245a0de415443e399ae336c0c4951126e633741c6c2612f050de6321864719b50aa6ad68ae0853b0aa4382870b010a036c79e82290c0e0a742e597610cb50aa611b835901b61c749d9837905510cd61c683e3066a15ec2c38ce5260608a466b864119fd0f8e2bd8c8c866b0bf42bd8334871b15ec6804379824a231c4a0897b234e2602154c5df01b61aaca4f82a8866b340411e89e685ff5aa4a7042a99e7a4ecc538870b0e0a0e5415481110ba248b49c5891285531aac79e84e50e0a149ca7085ab0b52451c3ee868a846f1c141ac808501b61c745e78baf178e06242bd8bd11c7a16546c285a0841f1c24a7285d7077e598443a40db81b60c32103d38b043a182a0fdd5992c19036e00a808506b209f42ca80db03f6293467885390e3a34020fdd6d70e0a07ec6458bc51496062417e857b025a1c7467c85410622459c66a87a50f5a24bc409876f19c6155c22e81ac83f707ec51a85390e3a45520fdc4df0aee06242aa8817231a1c7473f85392dee28420ebc6650cb1036e131815b010a0d64b6b8595002a09f415480db065207ec60d8baf191a32b464581d70da61b0417d84df0f4a44ac40986a10aa61c4c21c85d30cca19520fdc5b303f62e6c61a8c33026615ec0c484df2c5a48aa0fdc6dd06d607ec6788963178a258456d85450af60624404823710da138c270820f040e1c8a0fdc36b059a2f1c09981fa859b16140c484df046d036e2ca8705055216ac1ba819922a6036c8aa8c8b0a6a134c64340db859a34046788c35178e0dac09980da859b15ec0c490252cd60dac26f8b9b0aaa04cc9d68816855330fc64b8bd11a0633ec3ca84df0aee06242aa92e3102d098e38587050ba108deb8b974a83d720443ae41d79836543c5d741d38dba0ca20c2c1890af6168200ac70b0e0a00542e84173977a04cc65a412f973204cc6104129977e04cc65b4045975a04cc6334041828205f200ac359010a08fc0cc801520561c1431240158e161c142e581a1002a3e5c0208045002a1c14094817f0302054c3a640158b6601042d581a1002a067c0ad835904fa06c4077812f02e63dac96087550eae45bc8f587750e7607940c28f8905320a8c7c28f7703d6496c1318f811f420b341bc418586b20dfc1ba8fa082e7010400a806d0342067c0978179099a0f9a097c35902e20dd40028fe105420aa41538fcd1f863f4412a8334802b01040d0819f002904a6804892f212d00560ad808502524b048b78015025e05d475b82a105523bfc0f58eec825f001415082a91f9a07ac7e140158252043c02f808d002a05d409740159d6e5c141548a551e6a3bb400a8f28825f02340c1976f2e0a0aa452a8feb1f8600547f14129825205c40ba8edc82533eec0b98eca824f461c717404580820d64385870504fa4ecc71e8f3d0286295402292112811011679e87051c7a4ecc0a18a71008a05d48158f3d14e24ecc3828e3d008a05d452a8fbe808b2954272870b0e121c140bf812702520112095c0e726ad04a609a84e500d6146c8a3838f02523f9c46381a11f6904a609a815b06ea04ac72191ab280604a2095c029061504a60d08f6b1f423e142208f80824f05fc52a814309ca1c2c3828ff71eea06cc07481270a360e3c03583750252231c81e4129826a056c3848e4310ea5bba093c4e5008b1e7c19440418b6602141ac870b0e0a09f41c686f1008229c49d98f3d0272049408481110226011471c8ff700be17442b8913f228229542ca903b1dc63dd4048816301de00d40a481ab03661d543ab87430eea55b40f2845d1d321bfc5078a3d0f5e10ec17f8722808b021402093b3297e4ecc5388139022a044408480271e7a139438587090e0a172c2e885ab227e450452a80450a36451cb3093390bae1fa425f82b5011a06840d88f6b1f623edc75b8621092603bc8e640459e7a174452a84e50f3e0cac7df4041810a0d64385870504fa04f418685ab0b5206640eb80670a3a01047e08fe5011a018c2e8976f2e0a0a8415482a714aa06c47f58fcd1f863f447f1848f07120adc0f5804501ea0614743404186b2066409782370312) (q (ReplayFast.packedGroup 6 0x204c907876f10064db42aa8339035a140c24881c306d203a49a7423f802a0c3426382fd008a021413e8621031208f4a1c823f18d11886310830d008a131c91587a5241e394c00a808518d118861868045098e48ac3d2920f05fa5b6c3d6876f1026097c37a80150e1615ec8b381ad1a825f8c310845d26da360a310c30d008a131c91587a5241e5b6c00a870b2fc616841fc425f861a131c0228015010a097c6828d91031248ac3d2920f2db6369a12fc30d008a1b7400a86210dfa197c12f8cd919ce4c0c6798adf286e4fc46ff425f8c42197c37e830d098e0bf40228015010a09f491587ab0f4a1eb43d78789241e1dbc43495110ca6364c0c496311626076419c81ad04220dfc6ec825e8ca70c3402284c724561e9490786210cbe005404287050cee062469886531aad19de1c693728ca719c4aa74621861a131c17e86f5008a00540428621291e279c2bd823c8c43190c8b38f790c4215ec6984621a60658aa263c621002a0d642638c9d0cee191c56644c7898e18841868045002a0d6438597e30ca632fa33bc30d06b200543108045198a597446b464f8d76271a2d0c3c32631131e00a8359008a0c3431080852fa232bca1b969d19721bcc382864f0ca632fc95b84c70b42412498c82a32d69194e1ac8acd27e23312327c6bb108e1c9c430918d10020c54a909553040a0e8c3058cbe8b43197c2d08cbe8c430784310808506b20054be8830d008a54946454621810a0d6400a97d1061a011438581e1191a1bcc31089b318351886272853b190e4c0cbf18c891922197cb1d8c1a8bd759bc651430d802a0d641868bb703c22eba186c015010a0c345fe8189179217ac31087b30f9221845d28303246e2a9a310c7bb2e962e922f5c35f17490c36042830d0bd607843108b9b06d62f42310c18517a117ae0f0859717a117065348a1a8b5314c4484430d83c22f1a022c015061a01142a2ce1717490c36092870b0eda0c34022813318650cf619e85990a8a155a2d0c9a12091166621c826125e515162cb8cfa888b1b3431e86e2861b04cc00a870b024a1db402281e118bd0a760768598808b0c343858359008a0a7400a813314710c363858359008a0a7409280150eda315214ec125175e04cc3b68c8a808b0054042829d024a1b741ac870b008a1db46e68cf319e237fcb35843a808b021414e804502662f1c0c4830c8877165c0c2430d8d9e1b9443087bb10d62f42022c3590e160494022836b0eda5ffa14ec27d06be151406d4173865205ea06dc35f06061b3c3d987c910c248dc18f832107023c1407a8676808b44942a28860802b021406d871d008a05cc1af8015053a111414e812527660c341af8303087604cc3d987c910c248dc584430d86be1c2c38285a1180a0c345fd45a186be111622285458f76067cba54441894e114214ec12527660d7c382870b053a300c5fc830dadba0b3214ec29d0266363a14ec35f0b96165485688810f761104ba54015808a036c0b9835f06061c143858359002a1c74042829d061a0c443d287a722561ec490787c922425d2c842879d0da6599c85693bb248a126416181652d190c3660c8c03031221ac3e088872dba42b214ec04501b605cc04287050e16005413e823f061a48b414e44458e161c1444085a0861b1b3c1af86e310c2217c2e587bb22561654ba594c10312301214ec8c704fa005406d804502e608fc1af835906ea1c742a28709053a0c34321864706522f6c5ee8fd52b32517c36d85d700ae59b4bd0430d84fa005406d804502e608fc14e86cf06be1c14385830d0a82111455785a1adba5302222c3031102220c3dd87b5063e1d64190430d84fa005406d804502e608fc54f429d8c7a59da11fc35f0606503418887a50f5e1e9c3d8920f10d21f24af3974b246e0e0415c81b1021e059407a91ff242505ce022808506b21c1438596d70e3a151406d827d02e61704367823f0b9616ac2d4829d197a2efc4ab82fb0af6279c8b3830d194618ec66784450fba1a2c33c936e861b5f8c9818ccb0cbe32aa14ec5cb0ba20d942ca91a911061ed444087a7292e0b8447588c70b5625b4916868526de2ec433c96e2847f1c1438596dd06b2021406d87050e16011438e81730b824cbc14e823f0b52172a14eccad0d9e5b5c65e8bbf196e0beca1784df13ce5e943d287ad0d4217ac40185d319965184281423f8e0a1c2c1ac801501b61c7402281730b820214997830d047e151413e88eb0b420a722e0ccd1177a50bc3d285cb2256590a2d0c665118e1112186c6cf195a5b5c1b2893f2ffe32f417d84df285e279cbd287a50f5a1a8440185d30bd6140ca30877c853b531444088830f4e1ed44b6922d053905ce1ac80db0e0a1c2c00a871d008a09f409293b302520d943698173061a1c5444088830f4e1ed42e5922d0b2a25b414e430d8e0a199418685952a5a525a022c71d0a8a036c0428359008a168409293b3025d1686382870b0b96036c1ac80850a8a1c740228b991856308c2bd870b185a5b5c2ca85ab0b5216842e094cd0cca0d6449384448b831b0444088830f4e1ffc423886306220c5491c869f040a17cc5ae860b29ca0e8c61485030c763084bf18c1c8b430d645cc887f11d646a444087a7062a08142f99049184d0116382870b008a0d8418685950c42170406b8c6f0af606242d096da8b83) (ReplayFast.packedGroup 6 0x18561dd95ba8af30d2c0cc433d8e3e3ab20e9c2c7102d04fe10294b681933c542dd8f1080d7162448c40698b164f1a02dc48907c901062a68450802f016c00b80412946263a033c6f30af1019617d833c802f005c035806506521ba421a84d3019101060e980168043197c2ea8968802f22443768a19002e008445088950082163c9818f3d1f565f8c44983a3113a227a020ca19002e0084708889480430194033817e802f019c0328017024a05f427b888a802f1bb450c84f700ce005c02088a0802f4f642ca806b00ce538427b804100d601a40108017027e228c7eb8fc71e12227c30a86132669286603380651da52246033806502fe3b4c4484a17a9921ac49c84a138b1e48b2508c27906a9283e13993ab06a61acc0e7927f26f9276635b834d2ec9274e4e989d91b5e19146a449d98c7e18e46a249d395e62c6c31b8b1e938f13042688ec091971a5c18886990d3e232a4dec6652c3d260636396610a0e21d24bdc5dd03e2181a4bbc35f13b2506422249758092020a16dc2db29ae53941ec47a3802a0aca16dd4e507b5047602581f105b60472282c50502661e8a4b6c08b01223dca2b0c561094a0e724b0c359069d255e2c78512927f448c28842db85b607c449f905692a303d40748f648a1f390c28743b189fa010c1d8494189ea13cc018493f809608942eb974085b724fc16d907e927f07c482b8429009608943018f7e927b123425c493b9f36069c7ef4927a03e38bc304447988f24d82489c1bd094e4df2487c0510449242637886f519a1235e32f9174917f179c1388656911b059c966487d836606c47f9487386b209cc15748538d8216140998ecc9063456cb254829812e420a40bc0e7212520462f285e71c852026363930a900b449489694c485ff0bfc8ad47a98a6a14c45b1479f8de2254208ec11d01051e76ab38aaf0f1f08341088b348f13161c68f47758de21ea23acc5852a5d1d5684c8fb3050242ca394cd8f0a6636b2310c3b51275158e8b892c08abb00dc077816900e1138e04782b72409138634b831088f72aec560853115711176683928b2e190dbe38f8591099a1a2c23f80fd047d081e103959928a90c3613994da855b1984173820d06dd097e2b181430aba143211fc47f1ed211ea042c0851ad6198c5c740858cc2197c5b940458cc2197c5b74015802a011404294a304be18841ac82ad19861c2c186845d024a08fa22ecd9503120f8c63b430d9b2a0624b7b87a5241e0c32156c1e104bd0a6636885972335097e02280150e0a097c4288d0884bf097c0428705008a2144680425f808a40fc22e8cf90e160a64bf18cdf09c20f3467684b1077e0f4c1ac825f04fa45540c48d1312ee25ec0428ae503b6294c3b68c3d0652390c09a82330436066c80c9029048e416c85482ac89c3011481f845d19f21c2c9954299a07e011422e8cf909ca1c2c2858045207e343c12f8d1308ba33e43aa865f19da4c0c66f863706b209f48aa8189010a18841d184e10e0a1a143418299227e1962270cd130baa19942708d170422589c41885fc89c3344c2ea82fd12ea25e437986c10cca345c36885971426589c440888310621eec42c84c7107e17f443584e309c2186410a87288eab011481f845d19f21bcc12f80451a261754272862104fa455417e8015010a5f34360870b0e4e54acacb445d8e0a214427b8045002a021413e915503121174afa878f102d1c8e40289088cf306247294677978e06245d746539ca6507cbbb4621a9460114310425f808a40fc12f8621979e0054a9d44c78f76205419c869f10a51176b328d1684bf011481f827d04be45540428d01031200546848d170ce25ebc9a9826108724dcc8c990f487c750bc8cb8e5284bf097c00a8045010a40fc1ac83e303c2330a1f1d22b0f4a483c186818903c23652186d6db055307846d6425f802a011481f870b024a04cc0f0823f8eda360206bc4392efd011604280d7047e0c34263804504be14ec15494b2871b50ec89342a987fa0bf431d864715c62b740c487050552539410282a315ce0c4c34287a50cca589a12fc0d7047e131c1868045002a097c3238ade867b1b3c4f3425fa34e342a06bc30d098e0bf40228015010a48ac3d28813241e078406b91a713ce1a44366823d0af606249b9855904c210e49828daa81af0214022830d098e08fc0f0922b0f4a483c84287a70f9244ac13e80150c8e097c36f8b1701ae5b6c1b092450e2a06dc0ee818925e20adc24c89bd240d097e11f863b010a011418684c703c248ac3d788690f4a483c00a890f271e08f40c486771b5508fe12f81e1047d097e11f830d098e011400a80852f9a097c91595250f4a1ebc907886907c60cf46788cf5031254449b9838d19ed0f8e91587af10d21e9490783e2867b0c3402284c7002a0214be682fd0dea459c385932b0eda0edc9818e11067a48ac3d788690f5a1dbc3d2881305fa1bd48b386cf2872279c463845d2146197c3108e431491117667f8ce9031206b42dc845d0aad188632f951119d60da61389782867b30e432f8c3084bf005404297cd047e0c3426382fd008a1c2c91587a5241e097cbf18cd703120ce42428c2e84bf549491587a5241e204c17e8cf103120cf211fc30d098e0bf40228015010a1c2c13e825f047e5f3466c8cfd12ce5f8c0c48cf309be30dc91587a50f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec1b3886b18aa339a665d38f10d21f349a39617093221840588d2919b65dd41c08c97850607743c143678162327c64d97750cbe325a190c71f0d9e328c6a38d2f0b0a0d9c32f85111a49043e367848519964e3c9a3961710c2217c43484990f761ec43e68ce5060621acbc38321063e023408782bf19ce49140ec888899cf060c0c48fb919ad339664381d9146d332e67081d914c132de2428c4f189230746178c430d964d1c2c2859506ce078432f8cb7188d32f63218af4996f17346204cad889e19524b9c97310630c0c36787b310c2220449b83212a221c541158145106234f262ac303224a4464402941b10c221a424c87bb0f9a5e1cb639245056e315264bc5cd193106a66268c890f4a0c0c0d4831117bd32261b5912b241e216c2ca8c892e9532362cb94a89913060c7f64c6f86d606245d885f310d9315607a91fa976306242bd8bb0985b5cfcb254c238266279a5dfd5df0b123ee42d293410a4a44a41cb852a976321bc907886a975f1b4c42387170f6622042ca831f06421c545ccc22b028a20c633288308bd71b8c91c86cf189d12162f58c2f0bd6121464345eb8bd60d7cb378c4e82c740140b18f1e96df08349134b5f85f6168a5aec3a3024a4efa578c1891a652b7631e8d4295730e8c0928512953f161c2c08d1c952b2a5454f845908aa3e3a54fd0c508be3e4a54acf9521aa116c8634a79acda0f6253ad33928fd2606b858528802f005c4c0493f802e24fa414c0171051250600b89408a1f005c2874811802e204243ac01710e929ae00b8e42841f005c1074207802e081a0fdc01703f51f8600b87e08c4f005c31341e9802e07a2278c01709e129a600b8fe684ff005c13f4a4b802e47d2524c0172e31291600b97d484df005c1374a3d802e5f2a51dc017271528e600b93e69397005c4e54a23802e5d9a50dc0172391286600b96b6897f005c25f4a0f802e4f8a4e3c0172ba5265e00b95d6932b005ca764993802e51524c7c0172511249e00b93d28fbb005c3ee4853802e4dba424c017260d038e00b80e28063005c018478f802e448a3afc6610426214a390c66116bd19b699d856c8be308442ea82fb2aca4fd22f6c5f70be24fe2288c591099a174219fc7210bda3d0a160c8612a2106ee321863515e1062e04e81ac8163005c37886f30dea5fd44c98997132a34e405886c50bb225a4692892709ce162c288818b032606440dd844d089e1594ae980310d6e079c13c917329b609fc072833f12c22dac44e809d1bfa378c6f48df103860b0424a9218867f005c37880b12fea1bcc69c818b0326265c4b489270b16176427385110376113c018827929b619d40c8837a8377005c0c9858b0bb2139c28892f304f25b94018418b802e1bc4bfa80b10de634e44cb8969124e162c2ec84e70a223fb42b7844f2ba6062c1ab90ab29b5062e00b86f10de634e4bfa8997016225a4493858b09ce15bc226844f0d8a176428895d30d6e45cc7f6833f16d6349437a82790ca21e3c018889d021202746ed8e011bd237c424b82c90cda06ec424875f031525a600b85d90892196c13c896912820f4498c4969802e11242ec865b04f25cbc2338697068a0f441de97ca924f1bc43798d3909da1bc43798d3912d2349405885d90d8a5fd4493855f25e606f413b8b6b113a276404e86d90de21bcc69c8589131d249e05885d913821bc43798d3912d216243858d251a5e02c42ec86c52fea06f45b5809d113a271c1a88be1061204cc4938004938f1bc47c586d9131f57b46fc49698de21bcc69c84ed016217644b489c10de25fd405886c519c24bcc1a28919114525a637880b10bb21bcc69c89c10add0cfe1ac8a0e81631bc43798d39132e5fd405884e7067e227e34b8895877606761e7819c867f1bc43798d390162569400b8895067e1bc4bfa86f31a72064c69280b10b16139c6a38997152a388c5b5809d12d20d145f086270426561c44f8dde92d31bc4058896919c10cfe37897f50162338419f89698636228a44ac6f10de634e4058858b1123139cbaa478f9fda073c13b837a81631bc43798d3909da1bc43798d39016234bc6a389972fea4e44b97819308ce388c34b8af504422f84717878f0266381a34bc0172e5e06449c884490b1a4ccc8c584d1138e09fc13b865888cf005cb978193272211241a586270cb24c1c26880a31db102c63788d2f1a8e1bcc69c83d5112202c4276846681631bc469283ab0de634e4bfa870b0d2e157c05886f984e656ac0de46978de21c2cbfa86f90d321bdc1a98be104e604cc5b586972885119e3788d2f1a4a0eacbfa84671c4602c65b5809d1bda02c402788951c25119e3788db719c21bcc69c85690872119c451c1e11a81119e37897f50df21a5438f938516d62f8404e821308cd224637886f31a7213b437886f31a72228c2c494a31121228e3788d2f1a8e34941d586f31a725fd437c869511460d6419f8b6b17c215bc04e82130872119a451c3d50de234bc6a38d25075636dc48c89d111230f543788d2f1a8e34941d58db72fea3534af688911a96177cbc186db2a0d14461e9946b0a212286058889fa8a2013c288489d81625144028860a912b04cc5f044cf9a5a133c6a24893802e2504b8f8030833b005c1ec972f03260672448c6f70d2a519431a94669117078452d4817802e4aaa374c58d0e19) (ReplayFast.packedGroup 6 0x1984147426fafb609ba4e5c0d51395288ebe38a229437575450d4e9d8e3e4e125b0c57b17c91ea65b087a90a762dda74dc77d0cc22cda74cc57b2f9d24760cf891c9ab3385cb009604854b0a949cd4ad18b0e3562515cad10a6214fc5154e87974a14c45d04e7f8b0a557273ac5850b0e2f8a739c58718ad39660c0811102fd393e0e3927e8f8b14343e28a6a9c9718d45a44e498d9e1b3463d4cc7832230ec2b686b5292530ee0c8856e831b0d64016801b1436265c135818d01c52d265a48c3a975f16145d74ad1945a14e462f4acf998e2b3c31a8ad0998f190c31e8cc68cef31fc31a8c8287eb19dc1fa4c7598ea18d46394bbf977e2b8e31a864315c5318e6c685311b552e1eab18bf6960b31d42988c62960707845c348c3960a1b745819631118515f62be8bf30b062f9a721cc790a62319a71cc5850b02317a711c5870b022be2402d12510d21f3440295472c7d385e36d944c9c27161c6744e118b0216146be44e18b0a1604580443785f604cc1d584e0815f02bc21b4e0782a60bfa700c58502665092534ca6908c937fe27296349bfb21bc89585b9215937e605897bf1a8137c62d58e3c9bdb5a5478884112195378e86684111e25377e535876c98a7161c2bd8c529ab315ec6ac4ddb8d961c526e6c7a50f6246226dbcbc103c22f626c2cac3296e2aba6adcbfb296e319a6abc941031e4d8a698c359190f321c1554d1b8e3e4a0268cc0e303223ee2673c0a508fd33962c2858117e533761e6860499b325042b44cb7805e00b400f8cb68ba3163c2e84cd78af6161c6ad4ccb8c7a348265ecce30cc62d4a118c247046132de4638ca3932628ec3024c9b8ce651ea62ac3c718a90906120968528b5326668e866316c532360e39292990f54c41574c55adca231c30286b10bba143a1dec3bd0c090bfe2ed82fe989f134426080e2988b4e3c43487cd10c21eec1b0862d2da2491221bd4512dce10da422c465108a567a47cc65f11f1310e7f6912902fd31062c4870c983b07845704b038a622c0cb9d4b058c6a190cb18853116092efe686863d15c12ebe2c38d50960718f45814add95ba2eba461c8c316212e165978b79119e2e125d8c63b1b612ebe58e863d1b612c862c38afc95bb18d43218b20918718f46d141bb918606ec4618add15dd2bc60bd817f00925372534c4e70b160fa24cac6b10ad1261633886828987130c26b80e287f30fe45f749838e021a2a4b9d78913291e3e2c9878f0a1a142c1dd8a6a8f1f164c274878f14d60f3c289495dafde05e2487c2ab121e0aba464c4c501c5228e38f945c9123136434548718e061a1214ac663052921161db8a6a906348a49cb92448edf1bc4897473386b255f2324d4c52af658fa277c4ef14d104ee089813a898f0dacb7985970312131c44041a9821e337c0d4826383c234fa0d4c10f194231341818d450d7a353438f8bdf0c921b1c2c781a90cbe348c2668263123119260588d2d2f4a197c2888d228bd7133413141a98b1e31341b586d301622ec41b381a91a6d0d9eb6e8716867f165c17d86cf0d765bcc64688eb110217cca5a43238b1e5b62165c5951c79099626f833e830b1b6c165410f890a043c13286cf06460d9c2f58ce5060606144ae8cdb19b2160429f84e50c92291c32f866119a62d44a6b95bb077604945358bc1117e199472441858d9e53cc0f087330b2a06148cd8d31110211943d381252fe51cce0f0873310d61eec4184733830606247f68d308bd74e3c672886110be1eec644974b0312335c0f08d3086cf099436784850d760d9c181858f0e3e1b3c05885eb0b961654475919b0c6a190c44088830f761ed4bc3974b063e068cabc88708bd7163c38f85cb0a22165412f8185112234ca1b3c58f0e3e02c464f85cb0a22165464c919b0cbe161c39943239a8e338445186cf01621444692865f0b0e32f43954265890a313c6248c2f04ca0c860f08c4684cb1b2c35d871f0b1e14442e58c410b2a197c2c38716821f1214087826506420c8cb4e95e1288a0784693858506ce197c68e85eb0f821eec44389728bd75e1cba58261030606243378d3086cf1aeca10887f0b2a20c2191c48506ce0c0c2f5832319aa1614324865f19a617349da8595030a335a324c6bb01621f0c31a8baf19b90c8e05885110c92346432f85870645192628881dd03aa0c0c36780b10b0a0c8c32f8661130a260c324886b0f7a1f043dd88630f6a221c3e49237126e5314a608381057212649034649830606247dc8d1a8bd70c0c36780b11a52336c2c281d50a220c8c68f866315e221ac3de87bf0f821eec43187b50ede221c3e480db0bd648dc49b94c529820e040d686110c92126442288c895e3060c7dc8af08a231c7c28843678e3e02c464f8c9b190e1614191865f0a223262191c71f0d76211c89e888105c248c4a62432184ca1b3c0878ca31a8e3384af683211ca61ef443187b52a2224dc6a5822b0db63ae2190c18303123ee469c4265821e12146278c49183a310cb438585177e31140c285950b9a310432f87c30c862ad2087c485196e1b3c08786e510c2217c3dd87b10642056c1b38ce5060621acbc3941d06460c7c0dc81ed057e332c62a86cf0dca21840588a332af2099491a92c099cb321c0f08c9c86cf228c6704321890a0dd4b5e410f996e1214087815b06424e3c9a388610b2a)) (q (ReplayFast.packedGroup 6 0x111a30ac4e90c2931be3798c6e9bfb1bc46fe4ff38d824b1a107c20f28bd24b61a2892c9a63032c6984ff181ee4c7a427c387109d355e0688d569c0f175c70345f18d8217c2449cfd711253fae2c496d8868702541a14a4581fa29127f4c211257d3f8629a85009847197c57b8c23156d3e967d28fe11675171e13085c6854b09ccbe28fb51f06006c00f80691fce1acc15293aa9fcf06f448984509fcb5bccbc78fe386ba3dd63328732941f0d1c507425784ae3dd43954c2d8bbe30b27f0c6cf1edd2feebcc8bfa9ceb5f4c73a4fdf96f22cbca878b428c4714ec3114fdb813a2fba297c6dd227257142974fd9820659a23bcc77921d13e963308b3b0cbe3e925afc21116bd3e964e98b2a820f135403e810695273e945494fd7812a02642b64fd189a6162483e4cd9943233627e6c6652e01143e272850e9937176432d8c9b29b53f2e13b82de91a31aec4684fc984f228f27e1cc31173e307c8c88c5c997332e47a18cae9f835a045bb45018266509c28086e09f7f04ccb17950e9f7b14ec5964fbba2be1caa1b9c35904e60dca7dbd24b02553ed6be2805306653ece0e480e294731b6c51c4fb1951e198c57b4fab8e3e0c8a79dc5311e753ea629a8f429677197c3308b3a9f4b197c3308a8c959f3db45674fa18ce20cf257dc2e10e2d2a4e549866315f539762c38e5c9f2f19c42ef87052d925fe4a9b8984952f27b4a3f8658944f2bfc04e8a96854b289c0cb405180a20a927cac53f2d5914e629c8a3e88ef033417982d5190e0abc23b868892f7161c2bd8d5c80430eac010424392f6090a329c1890ca53e4e6c083ab1ac93e2e25f915c9eef0b741be4f518d561ab47bb837c899f3d442674f898d7a4ac27c2c2711ea53e0ebe2804f0665036601c80d89f0309fc32b4d1f9a3e1c821bec37d2bd215aa7bfc031089e189a656cf29012e205c65680309eef0b7416a86569eeb1a3c7a545d38ba63d5230cc5d50c3132962c28ca49ddb16147764f6b9ca63dac8904f338dba19047994f7387461782799c33d0351380e32f86fe9a17342c7998e029edb19c42ef95f89ed709840c1866e94d356945344f698de21bcc6d04f678d7a5ed27b2cd0914a53d8e0b681651da93d861a7837b1ebf0d3c0e383549ebb27b496586549e7f063c2b54f199e323d7479f4f19a1ca3c6420790e69ebb106c2008f1a9eb743740b290009a173314685835f18f13d66a22942d24e93d5e6a58d4d0c6a351a6f4c6f12c111c5e38f912f0e2e19942ca88710b95347e042853516db37a432f866116d91c863908d1f0cc62d927a9d7c305553d467a88f531b0d37a65bc86631aa132ae2c2857b1af13086bff966b06c20d94610499d8de21bd46f488e9995602745a748e1933a23a44704f558cb65a4432a4f53874a0ea46b54f51874e0ea46a94d0983b607646844f4fa12242941408fa29c971df47258e0a9e9b29f40f08a529e3f382c85d440ba1e23c7c20590ec9117222c5234f4b8d7a53fa7a4d0bf1e8f42dc20490b8949b29342cb8a4e9e8b5ae496283509e7f3c7c20290ec888f111c32d4f3b8a7229fa394c729150d3ce6aec86e29e1b3c3420a4f35a596171277ecefd0a4d3c3678683da9e5712547564f27871e45ca20acf2b082a109420c841f1e4d13be2ef93e509de00c2797c9ed28fe4e9271dc5df1c753cae20a8f2b0836104c79d4f2b9e5610848824537ac9a2dec29b8a0c9dfb037c9614ef7805a0f6a211c4230a7b280c29d89fe8847150429e8b14882f05eca40441588463bdc20a84171e7d3bde79c841d223930b63388c2d2f0537b66f690dc85b30b640d444818b261202778d07102ce3fe2763cec71de1183e30786110c26434a307d06b0c1e41da4f5c9eb1dee183c77e4f298cae196404c88168847442488184231e513c9602b83da93d718444f54f1381d24742786c38f0b893c2601b803500093bfe07781e49bdb535478b43ff9bda3bfa16cc2d907fe534c7884eff9e2e436420590d09de33bc486443ffa94e0ffc7864efba1a641dc30990e29de33c4c20290cc9ddb15ec6bd4b618b0e2d82775c57b18093ba62bd8d929dc75b6c0cf922a9dbf14d4b964edd8f862eb276bc135026e28ea1f9c6e310c2218c41983f284cb1ffc13241a59ca60694a10469b8d36140a768cf2d079a5f0410e893e98471b3c6114ecb812e024c1584ec1a12e3bca75fd4c5246658fa75ec19f1ca53aee2ca85cc98470bec6114eb98d9e1b8c43087a72b7e50ba74fc0550445274e108954292ef175c71d418b96ae384c0c58ce8927b55dcbfe820d164d2196a7a8864831b009c0c642ff8bae0bfa087c6dd021d06ee0dd89d281f303e449e44f18d9a25da12bc68d04ad00a601484f0816f122c05b48a983e222a244bc0f71d3d187e077861e908b225c4224579838e15e275bc4cd22ad1be61ac86f89397033c4e543bd8bb60ef24b6c08d12d93ad62c29520925b0d2cbd5437386e6195a1f9c6bd07e5213e243892c8fc31bc4427434386861f82113c587044d3ac602f95dc8ecb0af43b24a4581262912756c4112ea507a604b81e884af1bdc12b422d8d9e08b2278c01d09e111f60db847c8bc316342f04ea989da0fa2753c0f5298d004e0db8012816f06dc05b48a9803a22a2750c2b7254928f6bf38a3c858f0b1c8494e9f89124c023d4c6f5285514be3d4852e851f) (q (ReplayFast.packedGroup 6 0x2c8455941a5834a190c32f80db040a489c6168aaa845f036c1029227200a095a101c1a50c86190455a41a58b0e197c06d820504ad036e82481a501b633a442680db209206945f48d6d2092069406d8ce92092315c101942f0f4a1e9c89587c90e3e3afa101c12502664ecc6a841e3860e080a0c5c43904c2196a096c8872989036e0c5822f0b4e078c09682a504fa069482480da854b04b40d290492b22468cac681e10d761bc437f87af060221bc89587310f9a272463981d92c7e4eec85694c505c61a320f1c12d0316169c1178663034a41248d180db854a1df4ac681e303c2076415281a5209232fc53d88d11b22062406d83e283c70a940d2904918e6309c0f1843b145e234463545a7834a41249a4822f831604b42d3876b2766049432793b3024a29c479e81a520921aec38f83231c7a2b442ca976126625dfc50986df176208bc3328de88c9f069482480651ce6193a3b5d049034a56243b545a7831641240d2812d0cc6169c9d98125034a412442e942f0f4a44ac38f831b1c7a00542ca90ad172121761668b428b4f2cbc166c0150635062e166818b209206940968baf2692169c42e82fb0d761bc48b197a51bfa35f2166c18b209206940968baf05991f168c8952724890b3616688c70ed61f1417d890115463622480d72d2f4a14d437886f301623f446cd47c58e3e1aec6308c7f2e5a04cc37885350dfe1c9c62487af1002134c19e90ef22f6593c92686732ad25ca23b5cba71546304a166c7c31b123d5c609418b825a0694824866303160b349a493590dba5cb47ac8f6d1185169e63088cf18e50b369a49359119e04cc0328c728317062c3b58015034a412436e822d0b4e0b34a7c87a50f5e1e9c90788690f921f14bd38cb12aa22b3c0d447c58dba3184b96853503523e8463d863d15790b365fa8ba717720d7c3e28bff03120b34609886b0b2a1ef4ab588632aa22f6a3e2c71f1fd5169e3e2813318c232c41af85a71aee062406d8d888f8b2e9c5dc835f0b4e2ffc0c48c1301b721ac3dd80da8ed7069482486dd1fbe2cbc5bc8b430f4a1e9c38f972d22561f2468f84d30c922e422d3c06b06ea0974740418b834a41245d785a70ed63f840998065168631247d08fd11c92062c4f382fd184d1dae0d2904916da318400a86cf0dc6218443487bb0f9a5e9c1168cb08b4f06948248ba7165e1b3c00a86e310c221a43dd87cd2f4e2ee4116c0eb03160094035418b8b4e5f14359801f1fcd04b6096876b209206940c58d05045a0a943e288d1854a0054272858b08ca567c7549789026a3e1450c47c59872324429fccff098e3442116d049034a062c6828bcb0ed6384c5ab8663187208b4afe86f11a2108b65e58c390cc61aec09293bf08ca0e8c67f86f32a1616fc88f418ba09206945e5876b0d8e4ecc2c78125031504b682481a5179629440968d050a7e08b461c412da09206945e58a51025a1dac363858f03171f140c5476b91a241240d28cf5179604cc7098971286e38740c597c5066603ac2d3801f01421acc7f389132d8234620c5d049034a384c5ab86630ed6062c0c18c391f7257f43798cfe91a341240d28e1311a2324247bc01506b523465e58cf5026650dcb7b85350f5e336c4348f6d1a1a111457045038756140a45ed5bf234d229e1f98ab90c9d1f1600a89188b4f0cccbe293ab26ea03ac522801b038e065cbc689130b4e11344ca474fa6ea557c07545f782660c542fb917a886f0274a2942e987464efa0d2c1a505d25f4c3a784370c8639d45b08b9f0d9e1b8c42f88690f9a2fbc64483651766578c1528b2a85d310dc0d2864305d231747f48bee85d31b740d283290e9e10dc32186cb24721f0c430885f10d23e943d387bb22561ec43e687c506ca274c85694c52c7e240c480849905c20ba417281d501d620bc5d983750f32448449b8ea120991f160d28b9f27e2379480b887e8e9f10dc0d28c310d9e190c5e18f6f13a510de2c3865f034a190cbcd86dd06523b7473d874e834b10dc0d286350c822bf47b68ae8834b10dc55b86cf15b21aec37188610f4e1eec3e28aa12f323b14a878a8d15ee0a940d28ac68f8b10dc55b86cf15b21b8c43087bb20922a4c5508ec518460a9475e8ac6886f197c47b88c70c6a19045619049156a229c2c38a8b0d9e0bec21b88bd16122b7457a8b172f060614468965b0b16139c54c8a0504e21f12561d0490cbe23dc3208ab50c6a161c559cab315152ad65df8f6d15ad229e2c388a7153922f60f088bd11821a3a559cab315471bc45514ab395ba3e8457a4aa38d9e1aec42387c906ca2becb1f4a8b956a3db455f48a79536229c455868f155d23de2c388f70cbe2a2c3e183f30c9e0e8c1d5812515861d3c37981e1161201a44ab8b0a951723dc55985870cbe5e643a7843715161bd456d82a5158923de2c3865f07e60e8c1d58a9b15461d3c379959f1549234613e95bd015e4032466cb9d1eda2ea243fc13318a11a3e35d86f106ca44f40ea81dd11a221fc15e849911991a3624c888887e71aec1f9868f0d1a23da80bc2a5183d4056acf8be4886f161c32f84368cf32f0c5cf8bb30cf22f92808c6f10e4d403610995c6a00b161c5f54ff78cc2197c5954f578266193e327868d0d32279a5d8c6dd1eae19045d84969af8e25a2101c5e70405355e00d8d569fa31c7c7e844478bca) (ReplayFast.packedGroup 6 0x4a4417691910f32252c4a4882e84af323c61b8cfd03ef06243dc41a5a2be1b8c42f886922560694ac1827306b21f340fb81e1178e3f945cd41f784ca2f220d2d15f0dc621843dd825703c22ff46858ba50eb62eda094c2a7045e00a402285e902520d6413982870032111caec86e310c2217c434912b0f9a06940fb82a100ca4afc3ca8205054b0ccc3a780a7138d07deaec86e310be44ac43087a703ee07847bc87c30dc621a43e6885f0f6244ac43087ff0f4e0c042fb8c5f135235fca6293bb2c7e07643348667111107de0fb82a50b2e5e3c7f188ea854b0cd467941a5902a1ffc2f495830f9a09cc1ac81a503c209965d294c52c7e199417082a4834b2f245e282e3178d04a611782a70052069413282a100ca04a43ca835f033e1ee2132c0152dae3de43e1826503c248e443487cd10c21e9c36586bd2cba0ba44f3830f040a17bc3e2885909f232ba132d23910c21e9c0fb8265119e0cd6a878c3684cb3084679833f18650696153822f22be1b8c43087bb04ae5554153822f22be1b8c43087bb04ae21a43e6885f0f6244ac014827d2cf606947b682651d0e2e1c856963f0cd2199c07a85b9036e24344888bb72eee481a132d15f0dc621843dd82572dae1b7c0f086bd17fa2fcc5d28265176d06968af86e310c21eec12b87ff0bd2043c0f081a485d348e443487cd10c21ffc3d3965d061e17b410287c5197106965fe81a517e50a9e117804500520a9c052c4490b1a5b0c276844323824e440e482e908fe02944f7827f06690ba633d8335189d0a9e117804500521634b6180150ced0a8671c867884af0fd45e8422f808a00a400a8325004a346a101c2731ec107de678950f1869063ea0b84cd0e3e16442248677231611fc02980a5054e0a84344866f0c4e063c13f4029808a193c11780290b2607dc1018b351d722d1a101c5930dc6218441985e90cc21dac2e996c309ce4c0c44f41f7808a00a4327822f0dc621842f481f704061b8c29783e30f861bc442f80450d7a095c03292bf05f604942f786a084af2d040f08b388407164cb6184e726064e4410185950bca23ac59b819d833a1a5a0fbc6f10b2620cc33095c52af256ccb6184e70ba61a5cb978203079e064c40b40298c9e08bc0228029099207dc426918b074613cc3308bfb0b0a0fca0fbc0290c9e08bc3718861102a1ffc3d380450bd21ba427d87c303ee0ba4297950f04ad14bea9c8b2683ef13242c684490c42462c23f823f078a032cb2280fd03ee4b7451e8279143507de74d96b30cd900a6327822f0dc6218401481f709e72e2c5be88cf166907de36e95ed0d7a19845fd8df90b0a4e9a014c64f045e1b8c43087ff0dd213ec3e1802903ee095eaad8b5283ef14bc0fb972d165107de1d48b5503c23f02014c0450bd216342248029231611fc02983db0bca13cc1014029808a1124bbf864f045e1634b6184fb0f8617a4268887f09da217423386971876080c12b81f70052313c13f86b30d021d847e5487f86b63a6c12b88eb0cf6165450b44fb8dfa13ea42ec4ed238230ec1a2827f0cb11ba637886612b8a1b7a327c6cb0d9e193c8af422f808a08bc2d480450e3e08bc404835b282e13342f486e910ba0d0402286bd0dc61dac430885f166a2d1c5ca8b830f4e50bc17d85d50de60494350c6a109bb1374976476b8dc65e644308eeb0ed52176022871f11461994165933486835e0c1a08e3a8dd3139c44a918a845f011411786e9109b3bb437188610f4e1dac5be8b352a1e2d1a3b5d7992af21bcc60246e9808a228c3328ebb26691b7e6728fba8d2b164c453468d8b1a5b0c2d146799c86140463346778b1a112437486a70d4a15a49b194c9039219d413f85f9989e339a2e9c59309ce11242f08e47074600ac2e985f88c9f5e645a346498f9e4ad22d4c3c11e7913ee91c88610de21af4bba88470b0213ec67245a7af1e3f34a2b45a3889206f437c86b108cd0f8e2bd858116fd0ba65a08b3d167e0b8e48e85a8854b22fc48742578dd21a9c3528202845f11241b74203a9924e443329674808b17a402241a587523ea2022c0db034a080c11782570c6a1904a8d82e30b020a943208045050e3db408742e39eda347212bc0db040a4afca8f422f8406069406d822f040a569caa187a50f4e44ac3e482212b4e190431a82570ce20a1c79942578e3e33ac6908d7109a61922117c1a50406036c10292bf01b60814a528b3b045e3164bc1828704c23f0a117c0db040a168ca8882fd10c2307c3d38359062a0c6c43f420384060694a8b4203834a080c31a864117d63e845e94203834a2f0c5cf86cf01b61b8c43087bb04065e0c130912117660a1c110420397862e7c36786e310d21f3442f912b10c220cc06d820517d608bc2ea8ff70bfa1c7c10184d30c922fba101c3a30e3e21843dd8bd307522f8cb1e858f270a19e42a69014834b036c102865f034a5294320820304ae0b8c7b68a9e85c7095c06d865f054b08144ee82a51eda5dfc36e95ed2b4a0612152c9dd0d761bc43cf86ff0f5e0c3c17c8f6d0dba38ecaef425781b6081412b865f244e161c4ee94a50d7619dcaa187ab0f5e463441b86ff00ce1a542ff83a318c6567c6cf42578cbe489c2c389dd0d761bc43cf88570dfe2c1441b87af061e0c5434e812505d217fa101c0db040a080c0d2865f294a1904913979b185a)))) (q (q (ReplayFast.packedGroup 6 0x176498c849b28f65fac27380171fda162c4b94163950e0dac52140af8d6e459408f8a48802f126c04c85d90f3202bc13a84db02064c64824849b28f602641c885d90f3209d405785e52fd6119400b86af12ee4ffc2ec80990f32058c13ac71f2ff2214a0b1c49b263251ec2ec80af2fd611940b183910132412400b86c90d5e0494a5187991446159402c820508de0e8c2ca86c50a3e09d416386650cf61944a678357002a0e341698b331e822cd21c6c2d31f7a2cca169c3150f4a44ac3898b9715322d3c1c68b8a858f176432b820114d60cac7698a250a7a576a13ac5e5024a081413e82c72d9209d433282d3062a1e9489587131ae6359c62e853b13650b4e5f78bed17ce14ec7a042c78e1a265c33d93e90cad09d60928205095e10e4b64866504ea0c54ac584630fd61fbc895882d0e2630643118c0c84eb1eac3d287ef2256118c389958e82c74c641c885d9015e5fac04c9049002e1b2409294a30f32126ca3d8565040a11bc1d18595087202c40b186650cf6533c00a81d30d820c543d2912b0e2634941138b6a83a702c45ef8bd316521aec1134163a6320e4424d80992092176400b91732946295451180590cae5b24100899714d60cac2428a2503a502be3cc8a2309364c64a3d8565209208141d185d90ac2165425780990d8a0ff4213842d139e134c26b84c304fe3e04169827528b609dca518261149202bc0b1851f2cbd058ea9981092e3a21f4b74812502c62cdc6108d0b233a308435f8d0b1c0a14c46b98909042d058e0b18795058e43dc8538f23200e03d444642c78f2a0b1c909875d22de1f8c39d87b71e363c844f592d48f6f03bc03c42c79daa400c7fd8951058d1e6624d93190b5e51ea3cad6890f2a096c12990608f2b3c0c1288ef48f0b0444941887485430a84bfe8bcb04162d5a0e9d0671e1642dc7c681d321811daea3f932d0d051d860f9827b27d65fda3add3ab0d6606f23a7c3ab1d691bd61ac85d9061a09cc99f84471436271c16e82028dd3083456043698d823b32037c4e52b760e8c1148da529ae18549818d3f162a19141b48c0b1a7e2c5453e806f28c63694322821110f63bba1b4c12513ae29ac605824d0baa26d46d4836917111b7e5158a308d43145c28f91648d2b146c28a91648b4f218442f88152256169a347c02915dd1a060bf8ed313f10ae607882b91d5919e62438455233d19dea6b93608cdb00ec077807288af05b422b464f94fe28b41b28a4e82c73d8c0b14621a4ba2b522f7cf1b080e3c722f6c01b1ded1796066930c8ba72a4404e8af88b6b01740318f0e8afb26dc5064539a0d61254839452f85ce0a5215fc1ed057e1e0a27dc7b7108a139c00e82e9a2ca0ba227cc4492d1d13ce4e78ed7278113761e183c70af9112e2c684491c8d110e9f48f808877262c9d243f58bb253221f9c1f104610f8e13f8682878b1af447c43a18b022c521b7c133160d0d7e0998b7a868716042c28b76867f0624601433588960edc1d043018d7a160c01042ed8de23d2a052c015014a19da174d4031ea50a9e08288c8854317a449e4265985a06ea12bd165006108be79d95ea83ef3e1c32b827900610696017935a821f3e5429c8cae8053043c02281a50ce20a1c4518f6d008a177ca6480290c6a1904058964b045607dc190822f04ae2dac74c95bc84af0bec8c487b303c21e9caa28b62845f2ca45f088fd2b6623fc330868e83ef02c45e08c2f16a25f34ade41a5821e00a43218635118e011457181a5099208bc55f82570a2207dc6d588cf260636320fbc1e10de218d41488ee9139a07dc34782e10be626f434342578a220784604422f8992163422485a30c42462c23f823f078a0334b2280fd138e4b747e48f60834b00a40878ae30c6a1904463804517ba352c62580b106ca069469a857b067e07dc69e82e11a35069605884490b460dbc5b38d3d0b6a56f2087c0290c8217a40878f6d034907de1b292e90be65fa20d2c045005219042f4810f034a07dc31a86dd1c962b8c117851104ae09940f08daa84cb18d435e8c6f03c2364a12bcccf19760cfc660422f8c6a1af42248785276a39fc11786f51ed61ef43e0918d0dfe17cc914422f9966233c66041f783ee00a2096cf6b025a53220fbc0450c6a19042f4810f03ee11242888f6d0dba392c6418c2918da10ec63a41f78c8618d4bbf8abe834b011401486410c6a233432085e9021e069431a85111eda1b747258c1718022eec21d8c08834b18d40d2412d8f82199409641a588921324bbf8785182e2f3440293b5170d04a61ac827301d60ccc2238093014e271c50d94f11489019618a82f9040a1d3a014c0290bd208bc1538129034a01940fb81e1005208bc15381290bd201140d2806506b20064363859304ae0d7414395d90dc621843d38265187e274c573426591d60ddcb508665286222fc3c78a4c83ef0114363859304ae0d7414395d90dc621843d381f70e5e0b8407582052b7e0c5212bc273088e0d64399937506a618741a141f7986e274c56f40658bd20114014822f054e0694094859300ca07dc0f08eb9187d07de63c8d0b198a07dc6cb406584fa095c0f0923910c21b2cb6b80450b261af4be6869504ca019495f82fb024a17bc26e885884cb22f460d4257a47221a43e688610f4e342cb2e88eb06ee0c3c24c821104ae0e0407a82bd036e) (q (ReplayFast.packedGroup 6 0x36746b784df074a3efc6404525adee1e9490796ff030606247dc8d9c89bb43bc17084c30cca344c6da94950da63202261c71f0d0a128466680251a2636d417092450f9212c46ce87bb03125b6c60a44b18e3e005462044a186b20c6c6c586bf0e3e344c25882e1004a0c943868c411ade15cc6ce84a10de6572439944b186b20c6c38f8689095e134c2668d6f094236d4234c6f11b1635246b783a50b061afc234809b10e5128632f830d1b5d118e13582ae88c3064c7bf4313862654a43d685ff10061a6a21ac6630d821c9a205c6f12b011026537802903bd0dce36a86d119090aa6705840b055217ba1abcf3508290cae0998c64864f00dc4ef431f8aca5c9a169c08f261d0aa6210840f21d50a8e0d08f9a852b5dac1348b252b722cca134cb1b164a2e3a10fced91f1645da0f6d4db274a453431941d38bb209cc3058373029e3ed20e8c6d3063e598c42d41638ffe1e9cbba85850bed056625094da821f1af43608bda81931ebc3e08ee28047005ca44802308a24c6482480e1019e129c64d89050d0d008e00b80230d0e1934303867107e6005c011868b0e061c6c96e86870c9a181408783c7291219443388a9702b2181c02c8a1b0cca087c04c80c904360abc19490971bbe278a064cfed0b2a0f1c27382050746026421c88a102c609a401581d10e3222043d380c906ee11940928a6b062a0cac7a381d2819300ac45087a7019258cc5e740c98b7a1e9c4ce80c9108e38cc0d08de68193076404c80c92452377c51041d1ab1e0744154899d2bb207b414a8f7d1f3e3e7420486131a950a5616988e9034221b20f6cfa31e9e43cc395846116e9074668a8d172b3a338431d8fa282c712145a48d0b166e382c31d853b1f5e1d540f084b119dd043ea44801700461a1c32892dd0c9a181c3028059143608141d1868b0e36199410f809908720f5c087816303da0a540e88b36852b005c01186870c9a181c96e94890ca21a2c302805907ae087c332871b040a286c04c810f03da55249b2826980b2286419481e72136421c83390b9217e3e341288281241507b66438207065201f472c4163802e008c34394890ca21a2c38d864d0c0a181c96e805914360ca40b1410f8656043c0b1d0bb21ba41c484f82510c41043e9978163045e1b4c08786f10e2a426c8439067217242fc44081ed04a21e9c90582832a8613744234159843e005c011868b0e064b740ac86872912193430386050ca2016450d8fa70a49056600b80230d0e522434586c50c9a181c3028567015e087c7d3865125ba016450d870301320564bc0811904d107466858c21265e381429881d11212089a134c6070d161c6c96e936506520abc0bd900904d105664e786870d161c6c303860506520a540e281590a4209fc03e8434852b0164717819502f6032c8ec82699d8628944fb4023a092008c2eb91b50ce2592a064cb4d0cc632a2056c21d043600c2011d0490046157c36280c905460a5c05640c9a092008c064926526ca0652064c2952092501402882050046157c10f8fa705c2005c04c83312a26064480f844d0bb24c64b6080e32ad2270402c8a1901ca07a479481e70cfa0d5c0648179064d03261fe817b1d8614f413480c9113214ca134cec307fa130c39a878b0ea6528c2318495058a193c1348fdd211642340b08ffc8a7b1bc41bc8e0c8a673c2c78a8eb31e220b140458ff089873c240394295a0920814011855f0ace087c7d382e12912005c04c95870986544c1378a3b006218144e781f32fe22a5c28681250b8a36dc54f80b10d820c543d786ff052a078464c429581622d4414a8cd28987412426182a306b5130e82493eb0046157c36280ad8c3a536a011c5d90c0e176401187050e1602b49c34463940627cc23189fa892b3c2c8338253217d118e35d829482c71b7c5158c650a6631da087c36b021e38840b1422f845e1ca21fcd1cf16fa02746aa42d39fb62cd20e8c3f91ae5008e169867d094e5e444e080ad0132008c0fd87dd02ae07421c6c4290a55008e169867d29125e4416880510c0a01644cb82f724ca04049b28e2f00460d5e0ac86250301008e7178179064e3b0c01188dc85a752242ec93190cae01644cb93ea815b15942ad9049002e1a0ca67865101590ae64e38356815b0a8c05642758b121594953421f802e1c7c341864d094e1814a3d86510e3e1a2c30386c500d60a8c2c492a70aca02b61ad821f06ad005e2ec9319002e134c38f84d92fd65fe46f88a4a802f4c6413a8427093651ec00b80ad2a990a2e9f58684815b09d426b85d9139e4c6421684272092016424d947b002e0264356828b057200ac0f9821b29b63e04056867f1c5e0b4c0e2852a85a724a4163c6310c42237215cc4270d5a126ca3d809914924f2c2b587032ff2130c0ab852a851746d40f8862b149250f4bc187031e7e2ac213ad0490bca41fc98c839109361b142ec904928f65fac27380171fda02bc8b986c909b6041408180ff01ca1b6413a81e703e6086c1948a250b6a0ae4162828b21a2423c87090a1092a06dc452920685170b141458f1520e6433c7cc80351d9e4452145c2c503860a2c780909d1e56417a145c5b5058e1254169808b0516481a169cf7b1d5a3aca145ce230502174c513828b1cbe16e4ad842c7a1124b447c842b9a17a3c2c85b909b20ce42fc24a82b884eb) (ReplayFast.packedGroup 6 0x27c72b838f08525aa428a93390d0d00f607d8f7b20e2004c04f906f083e41a401e845308b241b41c8831f092500f604f906f20e2004c44b87f50fce03ec7bd81a71f8e032c01e81a10a9a12860599018883f03ec7bd809f20de117ca43889681b3027c080868700c6027c837848908be1284833828501ca107c81985b301b212ca250c10120be022c142809f20de039415d81b50e8d107e04f906f08be0a142a681a12032159422e906c81b31fdc90181fc817f5d8c836403d8196069c683812a8027004c04f906f20e616dc8384013a0e600f483580131ef6022c031809f20de0a147f880bf013e41bc245828501b23bcc080905f056e417407f87f724061944b86906c81b306dc04f906f09160a1407280cf018a1fdc41084b308a6116422f906d20d244eca3d40c5806a0a1439c84a0817f41dc0318285013e41bc05f90e90fee1fcc062881d0cd202da062c28524064b5205fc08b013e41bc1428ff0802700f48359073002641b407d8ef3013e41bc83980c5017e41a2062c6790fea1f9c5b840bfa0da0e240db80fd20be018c04f906f09160a1407280bf20ba3b6c27140bf80a641b407e80fb013e41bc05f80c5053e5a3c11140c59de6524406c9040817f0e2404f906f09160a149a64013813e41bc245828501ca12e4031809f20de122c14287f70fe6480c20f9055002500f683980c5007a41b405f8f7b083f03f420f40bfa0e6031401e906d017e3bcc080841fa0be0af415b84d520ed02fe01e906d017e027c837848b050a039420f87350e7e20743fe8e84883f00d414284a0807b027c837848b050a107c3fb87f50e721f9c3a1803d20be03f40808f7b1de600d4250cfef20e100f6142809f20de395c15d82bd056e419c83b905d09423dec22c803d208207cc2a8906900b213847798533098515467d6854d0aa215e480c4533819e031c1c7842900620fec8b9861b2cc113866b18aca89430b8414280fb1de641d45128dd50aba056c3b192c51f8d107e142809f20de039425984591ef603f49a5905e818b027c8379073091603147bd80fb01fe3bcc04f906f050a039417581c180ba1fdc3f987390026000403940ff850a027c83780e50971031604f906f20e6122c14280e5011603fc7fc805f0382031207fd073036e022c04f906f09160a14072841f018b20bc06287f30a9a12cc229845901fd107e142809f00ba3bcc20f807d20e2172444c816b15d63f1a20fc5c9130d0a1604f906f20e2099e20f907482573f1c082c56120d903fe8a6906c813f041407f810320be3dec77984a1013e358c095409f82063bcc04f9071022f109483a409f8e6a1f643c580ff1ef6395c04f80bf018206dc0da81b1036641cc83390191ff244a48b0833120ba0a1482084e10a3a41aa04fc0ff1ef6130c04f9077020603fc7bd810520be039408b82670ab614ca2b0c1a12032044c77c455b8e723bcc02e8433227e194482e84e30a7206842b290188a6704140818a25020a417c07f8f7b02063bcc250811704ce1ce402e80e513f23964299905d09c614e429ec1a121624062299c09f0ca241da26ac65120b9099e081810504ce289426c853284cf1cd43c5809f20ee040c07f8f7b020a417c06584d5144a194482e82b7050206841338fc520320cc472c8194822f1cdc3a181031de603fc7bd810520be41b4937906b022e109c512906908b64d44a55803d04fa0a042f490411d3e417208bd06d24de41ac04f90771cae14f40168115022e29d229ec1031de603fc7bd810520be032c6b1853d03423cdc80c453d820614ce838868115da1474292c5b920e512fe80c8109216112860818ef305d705b4838409fa0e20bac834810520be0af40818ef300ba03fc7bd80350116039420d8fef0e6a027c8398499036e20ba04fc10301fe3dec17590691de600d420d8fef013e124e0d09018813f1cdc3a1873505d641a4082905f057a040c779805d01fe3dec01a808b01ca124c753882f20ce06cc7fc8119013e116cb85906c813f027c14093ef20b9124e06580cd018e125c249906b20da51cc2b284bf22ed0bae082905f057a040c779805d01fe3dec01a808b01ca395c250906b092e41c42078fef0e6a1cf43ec882f0f4206dc0d881b320e640647fc84e120820a240ea949105d5138608c8103222e0464063851f0a2e0f941c188748987069c7e344a1884e033c1c79173228e1994b9041699de61d8c0b492c31f8d0d0e3f9900e825b387c38640d38ae604b4708802901a627441a18ce509c204b47088e3913a61eac41b907b185a39fa234c205209104b66528e392a663de451985d9025a25a4beb43d1828e17640a7827127260f444a04343802a0d0a0afc15f1f6d0e96b7b87a51026483c9b6859926e508de689823703c236a211bc237163e36d46898b9305ce305410592e9190108de68982371b6a0d946404237859a362c11b84a1074908de11b90ab1b6a130c1ac871f08d236bc36291350b92136433f90492a6221ca234c4c3059a172433f84af09a61334234865f1add137635f88ca89870b346c583a5982a149466642378e3e130c11b8d8b0d8e163c9c28c15199a19941d287a51e0d0e96895920f2dfe060c0c48d9d1fda165438c8db4846f13746a484c309ee30540998525199a0e943628e6d1c1e08dc09e81751e4a51fc78c43a586b2161438f8c41064a))) (q (ReplayFast.packedGroup 6 0x104c21090691de6015c04140eda0e202bc837826720e202bc83780ed20d613dc04f851d20e616dc2a1880b222103b683880af20de03b483880af20de101c1f080451ff214ac2ca85bf001a2f646a08c4706da0bec0e840ed8b7e41c4057906f080e011427b809f14b6150c0b7880d221e3bca06cd2c11ff101161fe9071015e41bc27b809f000241d446380d926061bb41cc8f7b01da0fc453580ff101a1cec6498ef30852567c2df8c55008903fe04f8e570a86151c2db80db0d2a41ca076d06f00024c0c1cc8f7b01da0ff483884f7013e41ac24485bf0a86202c1784045a012453454a8d65008a358206cc0af26060364838906f09ee0004a82800126c23dec1fe809f08523bcc649873b101a16fc2a140d9a0e241bc04f90692b3e10bc8a6906d08aa16fc53240af800202bc06c906901fe41b41c3812b25ca5a2c839906b09ee027c8388401093904ae06c80ff20da0ff4834838709ee027c99590951ef600fc22d83ad0fa21f5c3ec873f2e1a324c835842b1de503fe83880af0002126c26d80d909ee567c228839d229a00b41c1850b212a3dec83583fd013e127429e907281b302bc0008507113603641fe907501fe44fc24d811b0b5e3fb40e291488237231c835800101c609fc15a90770c1e125caba40ff81b210b477980af0002226c835907100ae41b404f80c521523dea06cc0af0002226c835907100ae027cb0985e5149641b48548f7b018a020c77940af81b241ac4ed846b015d03664ed9071013e11d42358f7b20da036407f816f22810366235906d20e2114c27b8ff901b20e2404f849d2e1a117483987df0a9a127c2d8916f0392041e960901881ff031477940d9881a41d2062c40f01830e24247934d192502bebbf9146813f056c00082eb1de6027c7fc815d24aa3f1a04fc2eb1de60004838816b00fe3f1a01ec139009e0302009c45909650006065803d1ef603ec057803d1ef603ec77980fd20be0004839809f20de0a14062905d00260a7ca4887b7046a1cfa062c05d011e0adc7f84013807a3dec07d8ef300ba03f482f800120e606dc04f906f0b76122c00986b30d5e1ad407280cd1cae07fc13d89d9068e4064833808d06fe5d6a01ec1a71f8e00f406580bf8342128201ec03d203202fc060c1a11ef502fe0008013007a3fb480c819f1f8e04543a6403d813e41bc00090730916004c065811f06920654833834d0386417401e8f7b01f603f4779905f1bae16ec1bf87771dfe02be0ad8168807b004c1a49067023e032c0ca834d20ba000483981c3013e41bc24580e5007a417c0808ef300ba0314a57403d8026047c0658195069a4174047834920ce0b1400090730386027c83780e505c20a040578ef30b7600f41bf81a703ca3f1c0ad804925ad02be04f906f000241cc24580130d661abc35a828501ca395c036805d006a602c14e8741292241b422f80af20d100f60009073013e41bc14287788073069c26a40018026027c837800120d200e401e8ef32dfa1cd439f87d90ea61ff40fe906b0a3a41c47fc92c12032047c2df8679216241b201ec039000241a4142809f20de040407d803d20be3dec835808b08be14748388ff90b7e017c0d981a70eca3f1c83b8049017e1d143ab880b2582150c80c84f7236102fe00986af013e41bc72b933d03420a0480c905d125a050a01cc039007a41ac28e907102ca3fe201ec00120d203ec06c8f7a8073056c009876302364c72000c09f20de0004244848720d641b428e8ff9007202fc7798ef1007902fe833838f00260a14063804d0852271c242403d9de600f439a875302924b0425f403d9de60a1464987b71ef603f45124039813e41bc000848d215641da000d071000200f4779816d007100f600986af0d6a031c026803d0a520e3c4e391b8807b03ec7bd80130d5e1ad408d851d2c9205bc26140398002004c142809f20de3bcc2df80391ff2046c28e911720d6015c887880d0a8613dc0a04039813e41bc01c875d0ffa403a01cc01325820d2480c4001a0ce41c401c8ef30202417c1bf82bb036a00047bd8285013e41bc06585bf007a056c0b581651f8e4b0c7fc403d81163c4c4b38959020e223a01cc1b500023dec0458013050a027c83780e500ba00d483880391fde1cd43a9882f058a0d8c0d093f320323fe41a6912880030a1404f906f01ca03ec07e8ef320be0dfc0da90710072000407f40398b7e05b490a8fee8027027c83780130072395c2468489090e41dc835906d0a2a146ca344039a0e200f4779816d013e41bc2df89df018241a401e8ef30026027c83780c71cae000c01b80391f8e410405f906b0c3e3fe428f85170f0902fe05f8f7b01fa00f4779907100260a14072851d1ff228940d9888c81ff01747538342818341c401e8ef3017e3dec0b6809f20de16fc07e905f050a19b439d873f0eee1ff407f80c11dfe0dfcb229066820b121c83640bf807a3bcc01a907100260a1404f906f0b7e3fbc39f87fd034240640959069020a114c22c80be820b0a1404f906f01ca032c0d384b31f8e121c082412b807a3bcc8388035050a3fbc39f87fd013e41bc2df8013019619e40d3812a89ab15847e3403da0e2004c142809f20de039406580fb1ef616fc01e906908be069c0d08fc72032158405984b9a0da153424386491f59107e28e8ff8807b00f483581010026) (q (ReplayFast.packedGroup 6 0x406401e8ef300923cf40a0403d80da05fc01e407f813e03b2022c04520e2051401c906b006a41a400185b3013e00042e4807f1de605fc01f873b101a150c27b813c80ff0124b9b4045812a051402f803920d600d48348003000212a40e490b10b9e02cc071906d231e153415a8091027a05fc0d98049010610ac837848701ee588a01fc03b1fdd00e60018039006a3cf201cc0391ef600fc0958ff8807f051400080391ef646ec1f0803520d2000c04f8e570a5616942d580150166452c80c81fd20dd00e601c8003006a026c75b4039807241b4247800107323dec01a906908b600fc1c290710802000c2d9809f25fe1f6c3ef87d3101a0ebc0148548807300041cc8f7b07c200e47fc80450a720684bd49018807341c401a90690802027c7fa8ef319261cd43ec971320e6073401c4045a0e200d48348401000616cc04f92ff0fbe45bc40692c10a92406406d8113203d00d600180350b120204835804500fe41b489f846f0b910116040906b20e2101c207804520dd020601a850901b238ba03fc001006a11e47bd80030b1241c42d9809f091e0e240408ef300fe3fe41f281b301d21f7c41581a122de1ddc80c88551d9202cc1b181c720cd0206000803508f23dec838809f018900d6040906f006a41ac83891451de6103c040906f228a3bcc52a8f7b00ae027c64987350e761d4c40680b709ee05040888113020e3fe205bd071000616cc04f8542810300d48359071013e00042448407016e1fdc3f98739010241b405f8f7b19263bcc03f8ff90366004205fc471073102de01a906b090641c2040d071080e061a01ac05720e2000c2d9809f0002036401a8ef308520204717816f09ee3fe405b906f0b9203fc2a188072c9e16943a980b3020d02de01a8ef30852015c000808102de0364717800302923dec05b8571276a16ac05f4035800600d483784cd016f03647178507228e1b6c02b80030fd21c7ca6780b7041d00d60a48f7b006a036483880030b66027c073845308b241b48a689df0916169483940e7813e41c42108c930e7e1ff407380030b6612cc245848720e614f48364149a0e2027c52a906f029a3bcc079842102921fdc39c8fff00f241048e58a24829b015c00084290105036600185b3013e0004084811102263fe480c81b901b23dec1cc8a5520de0414909875d0ffa0524bf78ef2829329548378001073241c400185b301e6108400b4105813e0ff42148ef320ea03cc00b87f70e7201e40b4965281b3044c2494045a28a3bca00bc45308e204142594013a29a148a001c0030026000400b846d0731005e0a48013002e3bcc215800100fe011429540c18ee60b940f24045802e3bcc0098149085641d47bd800309360ff408d81c90925005e7bd8017022640640a483fd013e324c39a87530222036200bc06d008a005c80f8eae802f004c00b90690292011480f907507fa3dec82085f50992036c8e94003800603047bd412b82221d32001d075118e0004001807f002e05242198ef320d241b41c3801307fa027c64980e708b61cd46ec94ad0f9e09f42f485f520820154111905d03420a04296901920be41dc0e282d110f10306027804524ce000e836801720d205241fe907520e2000c027804900aa3dec77990411d5e17d4a5540039ff241b4060809f02920ff4009842b20d65c343ef916f2582406400b90690366484c001812b0277114c22d90091ef504ae0a483fd2e1a1f7c40687db0fa6005c8348387013e11741d7854d005202cc2a481c90a4903067fc801720d205241fe8045013e3bcc01d80af0e6a1d4c960812a815f3bcc04f8077192605aa00bc01302920ff4022809f00ae10b42138ef320d6005c060906c802f3bcc8359071015e41d41c8849b07ba005c93b811a818329540608f7a802741bc83885bf002502de4639074802702dc834907120de05241fe809f0002004c214807f20d63fe424481b300221fcc24140118fb21d4c1f280112425004e83780f7027641cc05b906900ae41c40a483fd013e3bcc0a68f7b0382324c0bf873f039a1ff42b0906d090e004a0a6c0f700020e64229847120da121c25987f70fea1ce43f38fef000e10fa09dd06f0b2a02dc834805702920ff4022809f01ee05347fc8235027614ac80c8429032a4b0211ac595071a05fa0e0c0450276124a0a6d06f20e216dc0a483fd000201fc77990e9036e03dc04f87f70ff2070439c8777192601e47ff8eff1ef60b9482091cb20bd02de838906f02920ff404f8001046a41cc2db848b016e3fe403f8ef32dfa1cfc3fe81c3233d02de0db80f7091616dc04f8285016e167c2a6814d20324b043ae87fd04cd053604f81130386065c25981c70fee3ac4833875706da0532142c0f710461fe4133c1c3096508d61d18149000208d47fc807f273908d683790710b7e03dc0a483fd038608d480c8113039242c425c8196846b41bc0e1814920e216fc07b83fd03ff027c960875d0ffa12ea0fec56303f9070e000845308be0e647bd41959de6027c8b7873b192601e40b5cf7b144a05a68e58eae829341c402286ed2bda0494af095df2272050e17d8dcd285d04e64ba8ef2825746c480c40ed99261d347bd40af813e11d42358f7b018a41b2022c09f015e41bc838804501da03fc095813902fe296a09cc0af20de16fc838412b808a00044ba40ff8002) (ReplayFast.packedGroup 6 0x3dec01b906f0b7600040829360802f0ff401e809b1ef600dc83785bb01ee00e4836800107120114834805b2406005a022c03920da0e2401b803d20de16ec07b849108aa12cc3fb920300b5005e3fb8016807b011401c906d007a41a401b8491036e02440018fc720e2041c779819f203201442a6805f28b2011a02fc03920da024401e9069006e12440db8045020e3bcc0018fc709fa0e1c04f83fd085612748354051a0e200e48368037007a41a40488491036e01140838ef3070e11f440f87e7027610f2022c0b5007a011477980511de641a401b80031f8e027c83881810b7213f420d8a5b12ae2962028c0031f8e00f48348043006e027c1fe80730e76203483885b9279d01160228ff900a2417c02f905d058619fc83b405f808a3fe4028905f00063f1c0d397bd1ef5014600082bb056e0af4833905d20ee025c9564045807a41a40018fc7006e3c140228ef301363dec84b80031f8e042c01c906d0922027c1fe842b00e241aa022d16f0e7602d401e9069013e039a01ec00301fe3f1a01bc03920da000c7e3907320e200f4247848720d641bc02280511de600dc7f787350ea6147405b4051a0e600e4836803d091e41ac243906f08561474023c0031f8e05eca4080c4808b41c400181171de6011c0229068808f02fc8a0403da0e200f408b8ef301d203b201ec05120ee03e483381b520e241cc01c906d0122000c7e38001007a3bcc01b80ef01e60b1403f8828807b014483b80f920ce41cc0018fc70002046c02f8047058a00f4414405fa0e6018c835805f083d046e07b80f50235011e839805120ee12b407c9067036a00e4836809100063f1c000922f0f42026c7bd8093008e067c054901904fa072407182d120be0dfc177411ba0be19fc83740f380ba047a028c0ed00a241a48389073023604e477980f3025504e6210812a823703e483382c9036a41c401c906d0122000c7e3811b1de6017401b80ef023f46f47f7411b80a241a407c9067059241c48398003023641ac031811f02572954837411f807241b4048800101ee16fcbbc87fd002f005c9b0411b8852147420b405181f2419c16481b520e200e4836809100063f1c27e81071de6014402f8ff9034e3dec074811f007241b41c380031f8e010c1d687d10f9e10f42a6819f28b24062028c03920da024483880f920ce06d416481071de6000c7e38051018a03a61fe909680a300e4836809120e203e483381b50592041c77980031f8e13f41d19073023603dc07480f520de3dec82f907500a21f443ec829b20d610ac8a885c32082182c289980080a300e4836838700063f1c27e804307620eb42fa845300a2410208dc03920da02440da82c9020e3bcc1c380031f8e13f402192050faa04ec1d6410780ba106c07791bd007d03e68389073007241b40018fc70002073c07c849f124e41740839069008613f41c3811b1de6060402e841b01de00fc39b87390fa60eb422d8f7b0126212483b82d3036206cc80c8ff902324c7208dc0031f8e41cc08d90771dca031208dd073039e000407c849f124e046a08fc4532011046e01c81d6820f000c7e380f901ff295406240f9a0e2000c7e3809f20de16fc07c83271de503e6838906f000241cc04d8f7b0126212483b80f301ee16fc07c906b007241b41c49075276e480c3fb848281f30004049884920ee073c01c906d0952038c15a82cf20be03e43fd884f104a41a4335838f08524be2079d07100060ff42039481017e41aa076c09b1ef5039e929907480e33b843ae87e325fd00e60018fc700e200e200dc01b06124eac054407181363dec04c800100e241cc25285650392038c85881990056006c08f80a926ea09ac1ac8849059e516c487407181363dec21c80e720de01c483885b70916000c7e3809f2012114c2389069008613f420980ed09661fdc3ea880b076600a42a540ed81ce03dc83740719de603cc03840e781363dec21c846d01ce41cc8048ef301de01c2073c5652e0903661cb84a322e603648588df3032d03664f680990056006c08f84ee80e341c483680031f8e3bcc01b809f00e22aa483740718b2a41c40018fc71de600dc04f8001093601c406c84db07fa01cc39a87d90ea605847fc80e7113641ac29c907502360fac0d781cb0c1e1d2c83386510589039e83880031f8e027c83484fd2e2641ac8a68465030216e453640d980063f1c23680c5834e3dea038c4cd0b6641c40018fc71de600dc04f80c500e21cec40680d927a241a206cc003227e119426997eb0bb20f52062cef30006036489f8465018903662d9907100063f1c01b809f20d2106c27e8a08818b134cbf583d50c063aba05fc51d02f502de7828ff8815f153489f409b8006130a040c68b22a2181a03fc0031f8e00f60e48039833e406201ad6fd24c219e2001c035000600e479e803d1ff2044401a906920e23fd4779841b00fd00e601e8ff9006a41a483880030b66027c39d880d1e7a3fd4779841b0a9200d401e8ff9000600e48358f3d0a3a044480f85cd01b500f601a9069013e00f408990190102026c779803b25d602ba04dc03d0136000c01a906f01ee41a40e18081022640642d981fe813700f408a802d0036009c015803920d6395c2779142810300d48349071008b106483a403d806a41a48388001007a0ff420d8138807b051401a8003008a))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc6ac88a92c05046e6128bb70c863fa208bcacd176e3304a5181168213528c66181092d3a327408d8cc10c76034c08e804282370424a518cc32d3a047c021811b28be0e8c25a8bb6823f0814824811a823b14045db410b8b263b42084d4a31986327456686470216046c61286cf0dc221843d381092091042e085811b193a25342a08a3f0452139465390491cba04743b6850b026a0efc0568b4b159a198c32387c31989047608d82290b16061436e8cc1176e045c566411b997e046c0148cc282371b5c64e8cbf176e046c5668cc1023a164cb0d86370baa56fc126411d8c6e175402183a90266093208dcc9d197e2edc5668ca70cbe0e9c66286450422180441b86f10d7a397442b4117998618f461282330c1a0ca495f80010422090c65f410ba946330a084c2052a862eda083c7a713a50416194800081ff3a5c2028e8e80fb01f45a240fd8422280a07cc13f209103de1e3931881db528c51080ed143a017c2e040ed8dba03b2079c591270903b60148a2081d3032437f40e789ce0e4a071c12f06290316b5d8606817f0cac5d540b78bb6182202fc51100bd02d62c380a98cc61c9a051c1890749017e2ec805f0146176405496c100be5f1c05a8fb903220a9c13a40b5af8e1c7c05f80cf01be13141f140a980be176438f9515015202d405b80bfa912114205bc5d92f8e1b140358fb903220d147c040b58e3e2242054c05f0bb2028e0de968e80bf176430285d90c0e02a438f85d90146169419184ed00bd028e38f80a30ce61764bfc807f01523d74be38c9b0ec209c49f5918304820a7c345831b09b245148c3812701c6066c93b82c68153176482490ef0c0a3f449f58c9a81470a2ca6d407fad7e50f2038c2a32059018e03180710e3e1634b6184ed0d2d018e2c680710e3e5b0c03183bb09ce0f341e0819c80c7018c029858d00e21c7cb618705089201fc663847f04ee313a031c96900c601c438f858d2d861c6c38284492efe01fc13c8cc704ee088c1238941189e119c11f8ed9147a1cb407e83b51dce3c343478af2813f00f45724017802e0002038c07100fd026e4908a9b1512084c55e40978f3a2c745c8820b182501fe2c68449282219bc1b8865b0cb211840c886b10cea09fc62785690146087a03ec6e918f901ce2c2850080e311242c680710e1a0d148e040718b1a1a9c61d856900e201cc76c40718d4e16342b48c3b00e201ce26084d1131e20a4342407180c61634936823e80c716341ac8063299e00642d140638e3e1a3202fc5890ad24e444e0405d8bb206f410d821d2f92113c018405b89be169a028c2330001012e01184f506f9004e8258012808f1644a65404380861c6c42880438086011c6be40439b02010c5bb804b1602014431e8d7f2efe008c143837480a33604824820518be4afc5f9404b9b02317c0218b7717e6360c36789ab00961b8c430885f257e1eec895820503a60f446578d75031221aa025d31907865582023c0291b01010e679805100862c041738c5f04fa30b412185d92d6241946c196c124ca0d941bd907880872c0402380431a4e30b431f8d7e808f2c040258c5f01a6011a028cd7d0cc21af402580d30dfe2c041068c5f0f5e550c5f9404b8de2360a023cbf30d8207e2022c3652929010e33086631afa16846a7403d83c22c5201cc13309b900de82497c70006012c51d8605085a328c3c38037007a040401c403d8006012c51d8605085a328c3c381fb006e4c5401cd2dd03e607d401c91851c9e0d3a01cc3750046189a01bc00300965f1c51d8ca303e6195a01ac2371c1600ca016c6cd06e5005eb8a8efa80074c6421483c7078610b408e8e170096528c00192af23b245fc0df80cb019e37bc381832d2c8a008c00b852b0222046470c4017865a16c492c81930226005c01980351c15005e5a484bd1fa9000e98c84290c060f1c1e1842d005a009c08e8e17294617a41fe815b02a601f4295971d002e5ba40ba878126c25f241ba80230cb64e949f584ad21de000c01a8b49281500d61ba80331a16308431085310c7a4372019d77d217d000e0018236802f072418f827f2749000e08e81090002000c3088033002e436c855818d1c1642e2019d0df2156063478f401781ee16fc2a4880f100e202c42187530fee192c25d823308a6052ca9880328007437486c90010b7e06cc0f592128003000404d8f7b006a41a4001845326c1000e04d8f7b002e000c02e8ec0800700dc01e906f01ee00e48368491036e02440018fc7008648143a491eb033e4064028803d006a41a483780f7007241b401b8491036e02440018fc7013e0e3c0228fd31ff10116000809b1ef600d48348053015209f4049811928b244a4018826f06620d2c0f3924720b9010e04d8f7b006a41a402980170126000c0008e57056a010c7fc804500a2011c83b82bd0586417c7b8905c80a300f4837906b00a2101c8384051807241b41c49203007a016c8374047871e4b2c25586db0c36038c28c86b702ae0b6c4e381f50615011601e803720de16ec07b803920da1fdc8ac404380063f1c01b803d20de16ec07b803920da124425b81510fed00d600b803d01363dec01b906f0b7600e4836809f006a3b0200bc037007a41bc2dd80f7007241b424880031f8e0ff400b906900860e1c22a84b30fee1f54b839070802f005c835803d0136) (q (ReplayFast.packedGroup 6 0x4e1433d95728027013400981491e7a08fc09b81352b3e037c0e481cd29c6547454a9613032e0e9c7c781a1204d0736acf813701b600bc11241c9a29a3b1c0b7852b22ee020a06fc0eb0052011a049c38f2b41013619493bf02921394009804d012605249df974508ca065c70c409381be014c0aa96b9065a3862029c52b1e4e149a026c465277e4ecc009814922ee01340e681c91c322574196404d88ca4ecc2d884a929e248848bb8149277e5d140cb968b09ca1434237801500a60f6402c804d01b6195435989e9055206a2029c3950ca9011e1318cde802740240a4805307320f9c06581f500264b0c0238f3d047d011ead08ed3071e0ffc023401380a607d41f390090292004cad087f1072a0e3c1ff81bd0351004e02981f5201205fc09a83992c8a033c06583e7009e024c0a4801509ca1b1c79e959f016645dc124852305d2004c01883f707f61dfc1cd81bc84931abc290835105b107d61cc964501960f9c8048149002a0cb40b881f51e7a567c05991772e460d4420a81a883eb0cb40b8839902920054ad087f1072a0e3c18d852b029245dc0de8a6880a740240498149002a13949d98249065a11949df81f5004e4b7c52a8053019659148bb8031032e0e3c29186af06a217140d44249a76640240c0823f844600a4432422783c22c420fac677277d066e19f8bbc82e708147c44149802a0c6c07d8149078e21940b9802901f6088a0b9c0fb0db21baa0a4c0fb02924efc07b887a82934cac38180fb27b603ec9818f3d044d03ee27281492b3e4efc1e49303002a00bc7b680f729460064408850f07e2066c07d905b0fba0ca4112927701b63e0c01a40fb82924efc981959f005e03dc00a80191022143cb0883f1265605cc32882af190e425407d4173829221c4995402f805e07d20a4c1490b16163c0b980950132034406a97df0eb616c435588b11c4d05cea519303076e05242c581f50a1213941e4803102a605ca0fac5e7047d05261db83c709ca0f2498180150d8e1db4a5180191022377c13888bf046a3d4c33a861d09f607d415781490652402445c851b188508fe13882348477561411242358cae110432d422781b6088e6848f4c843f077c7ea8fcf06fe3d9207dc0fb086107feb9f905b055507960ff81e4841f0f6c02982b2840759445dd41ff847604f41fd96a909ca3bf20f2c1e5027907f62c1821103f3197c1d58312804f009cba241eb82662e9a0f3d22b02110796272877a83af0becb108365292e09240e841c78dfe3e243d78e2c804f00ac013878f0bd906d6a518117836a290402f811683874e940e0c375004506d60148a42822f045c08441b1a31a11a4aa141ab8baa274c10886392869045e0f08a34808f06c452381b50382297c05880ed008e281c08b866114ba17540d786390bf606ac1564047836a070452f871b0d86298405881c3146e0a1c9c28a5d0ae617540238a570cbe3d2c31c81ae808f0d64023888a838703b41b08831245252e417087a504c244acbc18a5d24624fb20e0c1c3038206d60da80ec8387190c0d741c181da4afc51441bf8d820c5c3d486ff05c208143e096cf055506e62ba85972c0d06d610881ae836303ac02f888a835f528c50181af005228020d7c05f294606bc0d8842301ee05aa0d8ca052092280c9c7886101da08143d3954313e906be50189fd13fe233c07641a78e4650ba08bc671022d067636795f682375f1c08d419b89d20cd20ccc5830a050656bef8f80831b32dc0d2403f883600fa08ac115203d062e2bb96de82175f9408541878056355a010c6bd004106167eb8cd882eb0ff429b416ba94605860b08aed15e6017c01480ea82d311a4974416183c22b5a0abcd4d1a82233c697410f81d630bc02f832081d7336c62481570b2a351c1b2810f0f2234a40758b65016216140b087212afe2bba0b0c5cd29e5055e6a380eb16ca582c577410f821e1b1ca738d3b0bd60c92087cd4719b631241b286d301d61e240ab8d450e3653cc390858f021e0d9a0abc78901d61c846a38cdb18920d9436980b10d765fa40f082e10e2e34ea075ccdb01d62f6a0a6c67508ed03ae0a68c9f18922bbc6a3836505f60a1c6a196570f6a03ac3e591a481d709cc1ac80eb121e08144de88be82a341640cb414d97b631246a38cdb0192221c0a690ad0b2a2bbc38d81e11a76172c36b85891a86194c699414d866206a20a5c5d92f8e06f452486f52f9104eeb2a8c76827304e46168c0880975e0c1368671117e5dfc2ef828728be01fc4e089930e06012c0c24139827204ec31e8aa6827318345e4813f04fa243460686d12946302caf2886110be21a43dd912b0f621f345d294c5215a19943338139021249148908937036e03d415f4139827e0c3409c414986b2080a08bc5df0e36261408b8684827f04ac09dd4a3181504be194805082573034378812f18121b34596812b180e18d43308eab0e560e8c069958b2b66018c2f0412b82564c62097c12f027300a4603412fa8be04ae1d18b2d181a1bc435d85d902562f9c8248205024d04ae1d18c0d0d961b741e183cd227213e44339498824f085c0c58226823f1764b49839f08a2038406780df088504761ac82f308c5046e02e81d2822f5b04a9b410982122b3408b94a31986046c65f811d2016010a08ec117159a528c661811b197e517c2eb810928de) (ReplayFast.packedGroup 6 0x77c05a858b0c5101a60318a6701da1b048c680b4809f280c076836105fa38d4506804f14ce063c111404f809e197c541805d80be088a027c0ed06c20bf471a8a0d00ba160c02786c714e5017637880ed0d8203a2027c57f096229f2005c6f10a5d002602e88ad00ba013c44088610f66068407c86dd001202f405c86cf224a1b8c0348365298a42b43328595001618343088089063a4c649d294db048e0004196815b24261d7441385b90b3e022c2a6913f0b91022e02e88c08017013c43081a1224a1ecc0058009017a02e405d866b10961d5c90b8239063a059490940898342013c4309511118901a6469805d809e218413b404f809e0814034805d034204a406d405d809e08143dd81a1209200a4131404f80ba013c03487a705160224479810b04d502263d3804f0516022403481a12a8600a448a85d902365b947f3408980ba01a43d381a101121bd4133405d8f761e9c07c808d0256394c84288f2809f065c03487ed0ed20224046808b01220724027805d03ea09bc6e9891483eb02340fa404f83921fb43dd804f04c609bc14d404f839213dc034804f03420224025805f05221b3422286e50a6223020e4c1c900d10246048808d102a4db427b87a7042e550c49a419789ee01a414e81c902520892034c79300d209340cb828505260a9c1249048849b081403487ed03421aec1269049052609bc2c182a2849b08144718907042641244d741978f4e2354aa188d88257065c47a4069809e09340d0802904ea412410287a70f2604acaa1822900d109d613a80f8849b0c6c1ad8281049a0d04148424d80be068436686e30c76284c075404f849a013c0d0812b00be00a448a412b81f206840f0812a849b013c12680f9059a023e0f08138809f013c3dd90850f4e023c0cbd5431249023e3dd9085009e08148248263042222ba027c04f032e068406d87a70f260814aa1806992620a1446c404f832e09340278069079a0882034c24d0f4e03e40278205062a0494187869f032e1e4c045808f00d20a34472969f11750a3640a808d01224e0a027c24d0b26065c3d3828d079e182ca68804f089220543c9808d0122022c047829e809f164c3d383cf29a220543c9808d0122022c0478481009e01a414fc29f13124e0c472429f811a02449c189be851b0a3417d9049034200a449c428d849a217c89587a701120c440928f2d051a1ac427581f70cca03e40d08029127253144f2428d849a1e9c188812525d909d60f089c8832f03e412688690f9a1e9c0448273032e111c15283590112168c0858273040a0c3c17c93ab1ebe05420cbc7a7049a06840cb810b83a6081418a830f024a0be4085811b07d909363dd8089049a0a3414f899904ea251414086f5135d0a7e126828d102a1da4046808b053e07246e98216853f02343b481f5811607d214dc943210a240a0e4c0890b4607243dd80f9011a023c14d428d8526412410282a7053e0926048808d102a4db410287bb0f2603e4045808f051a0b9c45588b3117642140318248854f1e4c07c808b011e238c14682e7116d0a4e3c980f901160a4c15388e328a622da153c2930f2603e4045808f053e2624a2988aa853f072446a4293902a1eec07c808d0122023c4d7899b26da26fc03189e5277a253a126c1a10d760a041498583049a0a7c82482a391ce198c42386f113c90a7e04687930ed2022c10282851ba62352126c453053a0814126429d81b60682126c4530f4e1da414e954304990a7640a87bb01f20224047891511e6085c890805d11e90a6e47a93bd12450a4e3d389af20920814145c9072a8624ca142c08b011e5fea140c029034109de0d08445185a0a4213ad085120d09be048808b0cbe4e820e4c769011a0722135c1a104cf00a449c95431229098e48a9085129d089640a87bb011a024410b8263210a0892131c8150f7625148428216849b02340458dd31265092646d88150f4e1e4c04680910116023c1028293061e1bf4331869f12861564b498449128d08969b68946842f0234048890726da242a07cc8fb042e0684014892b12de176402f878712d6256c29d80f8842f068410b896b00be00a44b7421792be161c0d0821711be08944b185312a1a23ea112c1a101b6081447d82250a7605244ad4225834252dc49542178342036c102895f0d76023c10b86f112fd07d66e98902839b1af470141ad80be04e20d0c1a10e3621440d0c979034207844ea41a1834226e436381ad138627c4378805f13c21af4047806b123e0734477835b0426018c10b89a2839b247c0d089b90d8e06b44e1858900be2784046808f1d3a063c4aa89a30b0e235a0d0c1ad138627c4378805f13c20234045891f1362068433088ee835b1c7c046808b0a9a15ec0fa881b0ee206b40928225039a26e2112c58f0ba2255c80d8a55227e172c2e7896c83eb15ec046809126da155c16589b883cf073c4f741cd9ba6247a0e4c08b1ba50686046808b1ba626c43b3920f210a255403189a30cbe046c4f041978dba004a09bc2730df21d6c727865881bf1b1c7188e768127079c09c404daf8e02b47c2803080270ca400982cd02920134ad083952b46024c284801509ca1b1c11f80df026e065c014870d0caa06f433d83750efa3d220cbc5bd2b6e538ca8e8775046d04dead083950126015c96f86db0f3605bc1ff8a790bca))) (q (ReplayFast.packedGroup 6 0x5740724047a946016c0758029008d016e2f4804700be043c02d9049040a023405482fb0362550c3e587a50f5e02ec3d888690296121491b816a8153017c047408d9782011c2ec808d2092081402d85e9021e1b3c0d892bf11063374054814b19c21214a1f81c2815305ac6168184811b17a4087808d08d2017c0238bc12bc252da046c05b0bd2043c02f85d9011e06c40ab888302d2531405d82e10cca052c34393a5038611ac302405b808e023413e85e9021e017c2ec80a9016244e409c8bd517c213e4892805b17ad02c62ec8607040a017c95f94b7185a34aa054c5d90c0a011c046827d2fd65a3a046c5e9021e017c2ec86bb01624124102808d19ba2a7c5e081b1257e02a40b58c2d1995023602f8cdd0bd2043c0478a9f0d7602c40d880a903c23472023cbdf189a046c0b08359008e353407580c91a6e263466f816b03ae08442ca85970b3a166c92f961f25d234fc043831b0eae17346968f05011905866268d4d16d2337c1b28bdf05f638d40b0414bab32074c0a59318823732840648d37189a06a402f8d3f098e3532064c0c917bd02360468d228193337c0648b6902d6082c6a686c105ce002c4188d2300c63282064cbdf008e046c0da8d230b0e328405880eb1a9a07340648cde823706d4691811b01d6197c14382370162161c1ef883701160582023c05f008d06d64c880a5a76a02920d0c307142103e629a80f8832f17c437b81aa80e714d4039418daae2083a01ec05f0079061631e864716cd05de7a8802282cb0d8400a81be82772b045568ae52c3e2c8a095d5130309045ebe386f482172eac1198aac820f027c11b813b0466078461e41038bb25f2413992f303f62702074d4c5215a12641b282fb0f9a1ebc39883812a86462407a81b701d10126109804882032b6c67d81070086045c67894a319f2042c08185d916a6040467b844510c2169c3d3869f2b9e2f1208bd4a319f2042c5a9810119ee045c6458adb088a21843d3969b1789045ea518cf90216040c2ec8b530d7633ec378806319c64124102812707464c62085d4a319f2041c67d8043020233dc085859719e2045c102812b19ea2f1456d863d2cb2322c0adc0630235045e083804319f6042c2cb8cf1294633e44b280a501b5042ea518cf919f6040467b8adb0c7a111499a88eb10c219941ae87a70e66322c08b82052092042c67a412b820233dc095863915b504ae5e2810119ee175408380d3186633ec3788f4b0cc22d4caa187ab0f4a21043d88adb0daa46541f7835d1eea308208bd2291789041e0838ada821708445e2410798661c7467c805f19ea040467b8b5f1789040e67a8b530cc2040467b8b6f15b504060808fa10dae2f1467c810100be33d456d810316a633ec6f282871915040e36b8cf90202017c67a8cd50c822f14ae28cfa82032594bc1977f0bbe1b5c67c8101050e09e40148cf50d8a0e7c0628a388203322cbbf867119f62f14069896519f2040467a945f29ca5afc102868708d6012c65e87a88203379456d40fda64a59a2040c60700be45447ec80808073018c01c40f98a76010a076c21d2091002600492e6810f002404340e980123cc2072c009111103660049474818300243a840bd9d8605dc02740bb83c22d8a05cc0071449024609c92ef021102361d582110cbe07f434e869f0bfe522c0cc4089a0ae07fa03dc6db03d9012633085fa8073088406d40118bb24c643c3947a801b0034a518da0801b301400680291b35003601c8b83002234e498c80f707460f0c6bd8d5f001900e601c80111a7200a46cd9049263217640c683c3161e08d431e973f2c06367a01cc0491b3601ec6bd88cf0071020e0998315047a3dba03dc011029234e2024c24b257e31c2008cc7100f6366c58794a31b42191c00886e70092218203dcd0300be07846cb4011a946368429d8d9700520042024c107180900e602f8d968023017c6cd400d89ee3bb401c4007a12e3e6c02480cb01ca040c08090d921420034008807b011205bc04190dd0b7e3e6c73c8071016603642a690d7090e116400387f522b1001e3f38743087a001cab64011a12e0042006d09721a20034008d46312750036024810321b2122408090a101ca425c0ad90dd0b7e101c0b5893b02de400400681b300220302041c27d0512423c92790508093020c0248089a12e24ea034c6db2919019e1b78aac80bb127c7d9404f94a6022408b804f00d2591c5338a770de603b4360805d2f065dfc338828704c2453450686630dfe1e5c0338a83051e280a033d45f227e550202ec06914ce013c11b805d0cbe198c5418a0d0bb200bc11881af065e0144518405d809e01a45338a7701da1b04033883501da06bc02e8a83011718e49bd4089809e01a4b238a6701da0224541865f01fa1ea2044c04f14ee062423480ed257a2a1a034c05d150e01a40da804f14ee03b41b08189257a38dc2be8223059a077a034c06914e6164c363804f14ee15ec37980ed0112283402e8dff1505022674e822280d3013c53b86f301da137c099806915061d7c5068287046e17547f98a3080d301a427b85d90f0e017c718406981da04cc0278a77034e28c2027ca8700ba013c08b806314ce1bc407686c11506197c0348a0d0b0e1c9c400874f002629ca034ca83009e045c0318a670de203b41098069062a03b4109865f0d82) (q (ReplayFast.packedGroup 6 0x3db46c980751b22058c1604075a0920814ab7808280bb00fc0148c6a80af003c079403f805200fc06d8057040a00ec5e59543231a33a435d8d11257e1bc405a8b57050e2efa02bc029007e036c102803b1796550c3d28c911a221ec489586cf06d6596472295e70e2a06745df8595173101162f3802b04f20c1c0d0814f2a0100762f3802b003a22fc0fb835a807f00a401d86cf17960bec022803f0a22341201fc06319fe25c4467803f0202007401585e7260607dc02386651a2214ec2cb8f40808b003c01d802917960bec36788f719220c9468288cf007e040401584e5089614fa01fc971119e596c080878f14a100ee01f803b0052011406d82050c1a304c56e92be808b00a401d81e10a22369a01fc03b185a00a46d8403b807e00a436e805700760b840f0804521de0992022cc2d1b4500ee367963f008a19943e58863224a1f2437880290dba1aec61681bb00760cf46b48da311861e3432e8b8d01f62a0202bc03f06ca1b3c371837711d6217c43487b10f9a0e0415e849906ca06dc07a866b0f8e209406080d900c20c7201fc365007e0174170871f00ae48c41bb405d807e0d94367872f00af183436e81bb067a199431d804706ca1b3ca4a82e121dd00fe014803f0052078436786e310d21f3442f87b106ca0ddc33388eb138a0e040ec81d5010e1d5c58882332cae0c741828ee0807f18f4113403b8a2207846d14039974e1b741948abd00720d6404d8221202600ec2228f9718f500ee43087a7033e0c5201ccabd0d9630e40d0803916860a1c139890f18f60d4c170863d2b8100e60078abd0dba0ca45d38c3904fa0b9c1058039044231ac06d9047064a499493e8c730b62413a012c3ab1f11003e531803b007e003c01286a30e021a9c35c816f253e1a2a01fc00f004a1a8c36386a70d725cf408885290856260a01dce79008e00ec738840d1ced00ee023803b1cde106473b403b801e1b143638a84801f003c02b803f004a1c1c380868b0d0a272c87784d701dd003e06486a9001e1c241a8803a801f00fc02e800f0d461a9c4c0405d80ea025402b803f004a1c04345868509ae0b5c02e40758d4a196a036c0950132034492c403b8d8a1b0c04b400f804a003c01f84a900ae1c1c38086c30d8e1a2c3428dd121de135c03680ef1b9e36f46e380e91b8203ac18c847a801f00fc254805707fa0094383870100da043c26b84d3084e1a1405d80ef001e39f47328e2901e2037c0b380dd00f1003e01287010d0a01d4735800f04b2094c71f974f1ca9003e036810f00ae109c05d802500ea38940b38707007e12a426b84d30e021a140778e6300760ff403b87350ea6476c0748e552686003c091407580761c1c01f84a900ae043c26b84d3004a1c0434280ef07fa03c406f80e500e903be16e81e681bf096c06f40e581ca1cf2074c0250e0237ac34240e58f42430c064c6c3065239b205dc0250e021a1402b84d7007e3a2c7338ea326aa231c12d873d1092046a036c51d007d015e02b80e50192011c05d840f084201b42668e9280af032402380bb00ae043a072c02513061a8c06486a7007e011c05d840f01ca14a402bc42500ad039612e86c70d8638c428e8e1502e239c205dc0c9021e02ec6de815704ba36ec0b88dc48177011c0a280bb1b9203fc6e840bb81921b1435186c70d4e097429480bb1b7503266e7803f004a1b1436380c901ca399c74583d52ea20e3c28e84531bee3c94ab88e2b1c3603bc0ae8e4c81cb6034023406d808e1b1436383d500d9032674a804708223a8a01fc6a30d4e148c01f9179021e032426680470d8a1b1c1ea80e4819345e401f80470192039607480e4819300fc08780250d8a1c2436383d508ea0e3c7929571031a0864064980281df096c12a8e5081bf093c12a8e5b2e9e394201fc6a30d4e148c35186a70a4e0094380810f0d0a109c26b917901be00fc7348e8d1d4a3a0c12d812081bf26b4956403f821e45e406f84d709a600943808685084e0ff401280ef007e5edc7328e8b118e096c0b692ad00f2037473e403f804a00fc7338ea304b6231c9aa92ad0e7a046eba38e80807f009438387090e021b1c2dc816d007e010c09c873b02661ddc08d815f1c120dfc0968e0f118e4ab20afc6c702e204f206fd179021e0094380815f1cc2037c26b8e772a12109c73786851cf200fc463825b0e7a4ab43d090c31cd9037e02391790e0e1b1438086c30d8e39dc2e5841b081e037c7378e71017606020afc6a31be90576144815e82af00946e187090d861b1c12e8dbb022258649eb8db9056636fc1448a0b02ea134c023411b836e3bfa087c025130504360f58c6081ff106420e8dce8193011c36380f92b99015e38387090e02011c07480c900ae097409640eb804a094c1288dc281931b143638427253101b603680c901fd03a6212841b1d1d0396c068e8a819303244cf8dca8193100c2088dc8812f382c014877c804b00946ee86c306521b141108e410542026cb20809706ca39b205dc0572531016e35f859700b502c642386ff110203a202dc4df0fc1002610881970466002492f92e900b6050a004c36505f61b442ea86bd27da587c4408883042a08242f987a710b21ed441f8617285e04349dd838b02ba06cc004408d8d7a1bfc3d7884711021ecc36885d5134e5314a1793bb0816016e08686690cce) (ReplayFast.packedGroup 6 0x39c07492fb263103a62ec86dd0c0a0e8c1e5968f249e008ca6d835d0cca0ddc6fd84ff16f9039e07b8006813b2c0c5ac407f88a622743c6809d1bc101ee2ef80c52f8e517cbbf839129ca5e0c0f980310ce20c34136829700fe1a1c235913f00f6008a068c10103c2010a03cd303000d00ee003803b00f203dc0748aae80f300ec03c80e702b600ec073807901a2004600685970bb20c3448981bd0cca3d0429d8011008d03ae298938f10c220543ff82e281cf001c06880eb01de238401d81db035e13cc7d888cf01cd03be06e803a81d7034436586f1007603aca2485d90f0e011a075c03b2092081406885810d961bc435d916328924c642ec8531008e0e8c1e38a8f024e2bda03cc0d100f200a460e407980f2001a074c0d1119e2c2203cc07901d203dc0759049040a18b46c240eb81d203444678ac880f3034429d804701ee01e406840e981a2039e0f08a9c81cb165406fc711001903762d0800681a300ec068805f15bd0346068803b0bb2017c003904902961e1c58b8139157608144de81c281a300ec2ec86bb00be001c82487870c0a2c5c548820515f202461d18090807700a4570803b157903262c996ed127d02ce06480b280f314c403c40c9817623da048c6f1024d00be048862f0271002e68794e3005e002c6d9402fa9c603440068db3019200bc6b540d19b660344a7140d9a9ae004a064c54d019233241ac80b4805f15340648cc906b2304422980d90f9203741c082e104e600bc48740dd86ca31f206cc45306b21e9c116831b040a49246c3400b963653ac5c78269001614446b540d1963653ac2c480d10176018c5c78269001635aa068c8f700d503260068d0f06c206241668d87182203060998e36801f003c350406b801e01aa05dc00f1d3902e60078874816b003c19240b3801e2462058c00f0c3902960078a1e8137003c9c2408d801e46aa045c00f2621021e1b495fd013501e60f0810080ef003c0a9852104ad01662c6800c800f011c04b805f010e03e436e97c700b201e40a58c2d0652022c00380a500ed01e6616809700b2021c023805f01f2056433295d92092081498c83a300be13e4372800d10c2217c3ff912b1e86010cbc78d5a80b3025c2ec86dd010e011c02f80f92092023402c83d72fd64e94979977f0cca5cac8d782052f8e017c0818297065201e2046d319012d021e61680970dba021c82485d926323374062924f19365a3c011805f0652591401580fc810f025c02f86dd0652176498c9049185a052c66e820504863d741ba81c3004619949798297010e01e603c808b0171021e023808d010d025e0148039807200fc61c4039807e02c463f8a15012e4ecc0238b43016a1c7c1918df1016600e205ac00f174e309c622853b18e6163c47b89188163025c01f82cd1429025e023803f174e3b7c630408d808e14ec04686dd0652001a046c6dd008e191c31d8c2d1626017c0dd408b808e017c045863b0c7e027a045d049040a011c11b8647157e52dc55540879bda378c20684251e1d01e6310809f2c2e361203bc5d90f0e011c98c90491eba0ffc239913f274a268433d94ce80eb1764062904909f246bcb4793650282412422693190bb203141eb83f3004601d4b22932480eb1764bfc93192f8e04c43459327085a01da015c0750bb201e432a80232f8e00ac98c90490bb201e432b81f313260ee416a807baf8e176406289410e0a1c0c98c837d0256064c4e3949313d101e603c87050e0617640629319209213b47bb8e4f215646140954079a63200ac1dc80750e0a1c0c2ec80c520925f1c011867d0cea4bcc0f98941132628f413d856f07d2090408c800300ef2894761817d035d00ae03a802b2b325a3c011870300ea039c03b856b0056080472794da80ef003c01590492b325a3c03a80e722ca1c143818565230a05da015c00f00ea039c01594a30e0a1c0c2ec80c526325f1c0188a19112632b41df92f30ade1654332867d00be391c9f7834d2ba2147c0a0817b1c62087c7a09730805701d407385d90e0601dc2b493190ad60314015812b004632340e14077a0924d9403a80e72632461c0ad807702b6070203bc70304be15ba03ac7030bb2031482497c7077a11241fa814f05ae07cc4a080312e5e4e440c38193105217e47aa405d8de21b0403b400d80ea017c02e800d29463662006c0750e3e021c03c805d0d7a01ec6018aa517461b5c0068c010de20d9436986390a222f945b0830106ce163c5f8407b80ba01eca518b0c80f701e402e8075042201ec04b82370baa18e4045883b011a1ebc023800d062a1bc40998f4b1af216a44bd409780ea02347d08046811b01ec02e807900ea19147b487250a2225ea03dc2110d7a021c03c80750dae0034378807b18da02c4b108ebb19ad01ee00686f100ea01e40d586390e4a1444629407980f2528c02e80751702198403d408780ba528c6804079801e017403a94a300f2366432f8d5d002a0c92041c3a9008d017603a805f00b901ee02f8d9880f3017c03a4077811a02c203ad4a300ea33f4680805d178e233c08080f72092011c102853b296e30d203ac00d03c2365409c807500ee011c11e805d0bb2412410280790dc631a431d961f19ba364c332807a80f3078409c8d9500ba412410288610f4e550c634407781ee017203ac043001a5cb43788535008e)))) (q (q (ReplayFast.packedGroup 6 0x220444387bb0f9a4914b6381dd03aa0a0c15b869f03de027c2cd87828177536c32c800b087219849b690f5007203d41668138814f03ec1b086fd0de20cec3e08887014e02ec8cd85970272017c05a800b039a041205dc6fd0d221c3c04f40a786c21bf48be93ed0d2205c406b8558813f155440d88190f822214744402b8b2a00aa04cc881298a03e2031c05f02f90186031806101323eac0ae409980c24ed42bd800c80c70264030818500c6083404f858501d5027e0a78061002a01aa031c09f0282053c031858500ea04b407a81a310d9027e2c2809081331614002406180c204ac09380d3079a051a030c1270256018c005812701a604ac37e815b02d2058c98180470c8a08447b985e2807b0784073403babda1412012c3a7008d00861ab8046802300f4008401b820a084c0864001804209cc05d80010036052c009401baf0605c4031930302ae011c09482050296002c2ea863702563d2a000c02104e60d640008593088e04a401281370296011400d811d1ec21ad411d401b86b2011404c80a708e200c406481130035009617a93c8800309ccbc186f702e20ca4122800100c2042c0a5800b0cbe03fc06d803b0012043a010c0bb022e00940e9800b02a202ec0a680bb04e65e0c0b8802503a60d6415582e1265e045c069835d027a002c069809f0c7200840684025822e09cc05d80252f8e040a012c14d001600940a8c65f02f905363788174804b5e0c0b8800b0baa0814069814d01fe0094080414daf0605c42ea820501a63e240f0815e827b44f407f411782520d6408b85a1003209cc223813d0d6a1abc3598309022a195c4899645014a0b7499380bd865202f209ec3590b42018c7af815106a9045e09e8117001504f60238063001a09cc05d978302e218dc2ea814d01a204a410285fd1072200c265813d031505361d480d0827b000c09c40bb827a05641ac871f0176053402b9523141e1a2a0acc13d0e3e015c1398d30827b0d6418d871f00ae06340e581cf0652172402f84d302b20f5457890c9009e5fb4204813d08ad06361ac871f017605341bd41878cbe002a0c2c05f0015000e001967c805f000c017400b8006002a083c003020d042e001810a8277000c09d403d800600f20c0c0032a7902f600180bc817f000c05f40678006019a027c003009d027e001809e82fb000ca8e417b8006066a03ec00300f905de0018222806b000c01a4175800656da0b8c003046d05ae001829480df000c037416980060e820b3c00306bd058e001959482c3000cb6a415f80063e4a0aec00312f5056e001897c82b3000c267415780063da20a7c0031955051600189088283000c3ac40858006021209fc0031c1504c60018b18825f000c478412d80065a62095c0032b69049e00185bc8247000c4d241218006246a08fc0031375046e0018c948233000c6a9410f8006316a086c00316e504160018bec81ff000c67640fd80062f3a07dc003177903e60018baa81eb000c5fc40f3800630f2078c00318c903be0018b1481db000c59140eb80062dea074c0031711039e0018b5a81c7000c5cb40dd800631da06dc0031ae503160018cd0813b000c6d6409780063212048c0031b1d01fe0018ca880f3000c6154075800632d2039c00312a501960018c18807f000c569403b80062bfa01cc003166500a60018aac8023000c572400780062b02002cb070007001c0148005007e036c10297c7002200ec07b8103000600e4222400380525f1c07b803f000a040c06d821b0bb203b46518c2d07e600ec36e832906ea2d240018494807f0374014403990c21e9c03a402980220014616803b0052392401c803f187231ec63f80730c7a469c430886913ce309c3d387cd00c901ce616803b0052111463d40398052001401c8149007e0432015c59701bd00460148073005630b400880db20ae00ec03f8079175a305c2788bd080ff052c0024079985a01fa015cc2d0022036c82b800500761b740158091029601e2048c091001a00ac616803b012e2ea426381ac812300ac616803b0122025c02f813903c22f3204bd6cb00be1512048c0050056056c616801101b6415c03fc03b0dba01e6101810480230014616803b0052004406e8c0f122e2e9c60985a32d962ee2008c02b00be04e4616802b048601e401d86dd00222eb40978c1680230034002801101d630b401d8ba1176a5b2c5fb402b805201ca002c029000a00ac039c03f174d00ae82480050bb230b41f9802b00be3ce4430813f00761aec06e80c52d1e493c01194db06ba19941bb8bad182e2fbc59a823300fd00ae0028c2d007600a435d863d181e2cc482485d901ba4c641028c1701222faa002cc2d007600a4002802b0c7a00fc63d402b807601cc105802b000a00a46168f39257e21843d3810d062901ce01580050442036c616803b00522e345bc8b850c7a01cc38f892f008d00ae002822101b64c0c04b400581ba039c02f80d301b61e04be3802b023e5a4c22695490076027410585d90dba001c302803700460e8c0e1835d2372199433a932700ea1e948958ddb02f20de411783f9000901d6aa1922901c500ae36e83290bb230b406e800701b6181407b936503d2326c0158074813b0374616803b00be03a431e809c81d3017c07480e701a503a602f80db040a30b48d78f3910c21e9c3ff830f0d3e) (q (ReplayFast.packedGroup 6 0x1bec11987e503a21ecc2ca854f01bd007e0c480c0803b16840089599077a052c2ec807b046205c4797813f06ea0ca4019401b8212078408d4017a45201d418a40038006024a000c0012fb6052c1ac82730df21ccc9ba83530ce61ad43578309003a006c00b81c5019203ac22380a50179005e39986732fb609fc3ee801710e5006e339827306b20aac094833305ea02c400d80a8803b00049ba801d02523e0a00ec00f0229006e055801f0081005e139896106120d641a986f901960284baf80bb138d004600b8511002e017c005801100c2003c042801b003a02fc078809700fa0eac37881f90d3a3e2200ec06105f6008402e80e30122004c00e402180c2039c0988101003b084c0fc401b821e036c00d879e802f005c06e81e101e5005e008800f05f6005c0b3813100260d9471a8066802f00440ba800f01a250bc00c87a52256463403086f10da657f421a866102fa002c00b85a1034e5784a1787ad10061bcc0c581e10ebe0e8c04e800b28be041c0a14019807a03a200bc0df01a6165421d401381f60242008c00f265e03f404f806100ca1bc43938801001e00e42ca80f5013e078409c805f0132002c28880c309be04140cf8198801f528c007802904ca528c01394a3002e0054008800f0052139400980d913b60eec09a80190f1e02e419481f1117e011436d92cb027e0dd40198170802f003c1108011a946003c005802909ca0184018801107460094add8048802300c400b94a3001e002c030801d002245ac30086f10d3220ec4768064803b528c01a800f001600842578031002e13942c989db07765f846ef802311ee00740f186650ce208ac04681710d92175430c883d0bf9008ea51800f001602d4022806f008e008a018d4a3006a003c00980151d9603644ed80310f1d011e330803c806b528c013c17729460cb401480471e790086a5180350042003c266823f0982133430a85930052276c23a846b2efe5f6402680272fbe01b4a4140278052003c4ed802709ca164cbc4878f04f2189a026c9db08d611d42c9876d001e528c47b813f06ea202404590530cf61e8c09788110ca900d6a51800f00520084009801100161af40308049004a013c09280350099013ea51800f00161db49df806b0de602bc7b3808e809b03e403286d3022500d603086bd278a404408540319d9609c440882b108e2196a011d4a3028a0184007811700150086a51832921b1005ea51800f02d5004600794a300260212007c00f277e003c3b6870300524f0c9d996e507a601aca5181770022180c04081790052003c9d996e507a61db4381806b29464f0c0bb80110c061c2c0a98155002e0104be38031009a5a4a00bd6e50c060f4c067916d03e60652008d4e50c0e1dac2ee8e0705fe520c8b6815501ad003ea51800f00be05da007d049009e4cac1df81350052528c194800f01aa038406780ad20fe0bdcbf78a250021003ea51832900be4124027932b077e08a402a802909ca014c0b780232a62136c010807714d6003c00b4021812a231c03840178052528c27294c302e2415c01080168047055411494a306524124027932b077e04d402a84e5018e0334b22807714d641fc0118069006a003c0f988770571014ea51832900be4124027932b077e08a401484e500a601b40438a6b2c8a07cc01192f2810f5fbc0bf404f80521c2c284804f010e182405b86b30d5617742eb80ed116229ac0f240ed9e8a5b342874087809e0444284870b00aa181435988b51475013e01482ff0a121812014c0f71eda528c0b8930302920214005816b00c200a407686f1009e2d74043402982d6002c2ea9303010a00a4032863905d9044e030806501fa044cb148038822f05ac8b54075826601d2076c097035603b2089c0f906ca03f2018c03104f23ca432d84a70081043604d80a713dd042e03280e301b600944da410380c2523a07dc13300c903ae0d28040809f1af40e340478dde013c02391411e2e05b486e4047a1b21bbc02790dd0b923d6c023851d21a10126082810d01b61bc40244011a9460042047d77f02e100e601580eb020a023c01c806100be019400586f1039a1e5c21b802881d71734047400d80b2034c0064047880e011a06bc54d0b6100362b6800c81a7112400640c98322003205dc44f001902a62af800c814f16b4006409b8b5e003204cc5a5001901ae2c5800c80af1624006402b8056199402b80010e65015e07e808f01fa019407d83610056199405394eb0de2027c030886f1026483c00a82cd00d603d4006817b09be0cec2e38558805703f405394eb00ca00ac04c813900ae03ec1b086f1013e0184437876f02f63a4202bc71f014e002c03286f1013e0d64143809b00ae0c6c0b88573045a05842ea8172813300ac00680fd014e53ac03286f1013e06e41b280f88057029ca758065013e02a405d81390132041401580611bd102ee05480fd014e53ac032809f00d60d6403080fb06c21dba04cc0fd014e002c03286f1078a0262054c0650da603e204fc0fd013e00e433080a8813f03f404f81050cbe02a6054800a813f01940c0871f031e015c04f40a780be060204fc00d02f603ec09080fd06c2027c40d88190f9a1f0444293bd2d8e3a2434981ef0b36167438a82c3192e491204fc6fd01f603f41b088f70242029c130978302e21b4405d86650e2a) (ReplayFast.packedGroup 4 0x17c10282071492196c13094b900760242006c00301fe197c00580f30013000c00097c7009641240e1824302e20814194866500a204ea002c0030002001403f811b018a197c005809f00be042401f859703ae01e2002c003000a036c048865f0016028c04f4005800a000c0008119023e04b432f800b013e017c0259049008605c410296a505310016001809f000a197c051800a800b03fc1b0801e800714440048005003a002c04f82fd00060244af680831c01000e004809f05fa1444198801d00161bf4006800302e25e0cbbf82610872034c01783370b2e1efc3e08819110e53bc2a9400d8012001404f82fd0a220cc400e800b0dfa04b41b080832bc204c4a1240038da2027c0048331003a002c3308003001a466c44088870f4e1eec3e6801724564bc409883810412084496c400d830616540c4800c80071b44004809f05fa144419883390f7a1f048c6888700060a64072919a8013002405a8015002100260088001003500160088015016a05d40088015016a00041ba813f1eda05c401684c90112001402c80df01365f8401180a70fba19d413682de800b05c400e800b0dee0014039811b007e01e4004809e800b05c400282fd013d001600e800b0baa001401080dd00b603c2002c0ef00b60012011c0d301be339c08640218606))) (q (ReplayFast.packedGroup 2 0x198c001808500be0062003c003000a018c042400580060004003800500fe197c005800900f1001e09197c7030d00160028003000e41240064007800a000c003800d8016197c0be80570165001e006800300021764025931907e6027c0048015230e00dc09f837506521254003401585fa4c641d1821b0bb2) (q (ReplayFast.packedGroup 1 0x1e13e8010800b00440f08001028a4cbc0158061000600140818165002500160a28061000601d4084872700be46340058315042200fa001c005000e) (ReplayFast.packedGroup 0 0xa51800f000a03f4001800701ce000408d81310205)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38905 : (runProg 6 (evenMask 217) (s38905,get4 s38905 0) p38905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h64 h78 h84 h90 h91 h96 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R (R Z7255 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4762 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5392 u90 90),Z1820,Z1820⟩,⟨Z2586,Z6099,Z2586,Z2586⟩⟩,⟨⟨Z189,Z3882,(R Z7616 u116 116),Z189⟩,⟨Z1079,Z4889,Z1079,Z1079⟩,⟨(R Z1975 u118 118),(R Z5501 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2924 120),(R Z6586 u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4269 u90 90),Z7802,(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z5150 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2159,(R Z5630 u96 96),Z2159,Z2159⟩,⟨(R u126 Z3200 126),(R Z6829 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4468 u96 96) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5772,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3501,(R Z6967 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R Z7339 u108 108),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4797 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R Z5421 u91 91),Z1836,Z1836⟩,⟨Z2656,Z6166,Z2656,Z2656⟩⟩,⟨⟨Z285,Z4042,(R (R Z7695 u28 28) u116 116),Z285⟩,⟨Z1110,(R (R Z5077 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2013 71),Z5530,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z6686,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4308 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R (R Z5186 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2235 107),Z5658,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3318,(R Z6854 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4535,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1706,(R (R Z5317 u90 90) u91 91),Z1706,Z1706⟩,⟨(R Z2426 u43 43),(R Z5837 u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3550,(R Z7005 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z7491 u28 28),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4820,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R Z5443 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2680,(R Z6362 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),(R Z4163 u84 84),(R Z7740 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z5567,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6737,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4372 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1478,(R Z5215 u91 91),Z1478,Z1478⟩,⟨Z2262,(R Z5692 u127 127),Z2262,Z2262⟩,⟨Z3372,(R Z6880 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R Z5340 u90 90) u96 96),Z1749,Z1749⟩,⟨(R Z2475 u64 64),Z5978,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,(R Z7064 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z7579,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z4848 u127 127),Z1023,Z1023⟩,⟨Z1940,(R Z5467 u91 91),Z1940,Z1940⟩,⟨(R u62 Z2790 62),(R Z6494 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4212,(R (R Z7766 u28 28) u116 116),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5121 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R (R Z5597 u96 96) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),Z6772,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z550,(R Z4429 u96 96),Z550,Z550⟩,⟨Z1557,Z5248,Z1557,Z1557⟩,⟨Z2332,Z5732,Z2332,Z2332⟩,⟨Z3445,(R Z6899 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4687,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1765,(R (R Z5362 u90 90) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6051,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7141 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,Z7265,(R u1 Z12 1)⟩,⟨Z873,Z4774,Z873,Z873⟩,⟨Z1824,(R Z5398 u90 90),Z1824,Z1824⟩,⟨(R Z2611 u118 118),Z6126,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z194,Z3895,(R Z7645 u28 28),Z194⟩,⟨Z1088,(R (R Z5058 u84 84) u91 91),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5510 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6610,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z387,(R Z4276 u90 90),(R (R Z7813 u108 108) u116 116),Z387⟩,⟨(R u121 Z1280 121),(R (R Z5156 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z5636 u96 96),Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R Z6837 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4487,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1672 1),Z5296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2377 126),(R Z5778 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,(R Z6988 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7357 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4801 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5426 u91 91),Z1848,Z1848⟩,⟨(R Z2660 u116 116),Z6202,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4126 u84 84) u90 90),Z7705,(R Z294 u78 78)⟩,⟨Z1119,(R (R Z5082 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z5540,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6713,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4318 u91 91) u96 96),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R Z5196 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5666,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3325,(R Z6859 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4563,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1726,(R (R Z5322 u90 90) u91 91),Z1726,Z1726⟩,⟨(R u107 Z2432 107),Z5845,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,Z7017,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,Z7515,(R u65 Z63 65)⟩,⟨Z971,(R Z4827 u96 96),Z971,Z971⟩,⟨(R u117 Z1905 117),(R Z5448 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2689 u56 56),Z6378,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R (R Z7744 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5105 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2068 120),Z5575,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4393,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,(R Z5222 u96 96),Z1485,Z1485⟩,⟨(R Z2267 u43 43),Z5700,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R (R Z5345 u90 90) u96 96),Z1753,Z1753⟩,⟨(R (R Z2502 u80 80) u108 108),Z5998,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3615,(R Z7103 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4858 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1950,(R Z5481 u91 91),Z1950,Z1950⟩,⟨Z2843,Z6522,Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4232,Z7776,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1199,(R Z5127 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2117 121),(R Z5602 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6795,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4442 u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1564,Z5256,Z1564,Z1564⟩,⟨(R Z2342 u125 125),Z5738,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,Z6910,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),Z4703,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R Z5367 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2560,Z6067,Z2560,Z2560⟩,⟨Z3670,Z7158,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R (R Z7288 u108 108) u116 116),(R u1 Z16 1)⟩,⟨Z879,(R (R Z4786 u90 90) u96 96),Z879,Z879⟩,⟨Z1828,(R Z5406 u90 90),Z1828,Z1828⟩,⟨Z2620,Z6138,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4002,(R Z7658 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5066 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5515 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6626,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4287 u90 90),(R Z7825 u116 116),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2187,(R (R Z5642 u96 96) u127 127),Z2187,Z2187⟩,⟨Z3231,(R Z6843 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z641,Z4508,Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5302 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),Z5817,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z6994 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7370,(R u65 Z34 65)⟩,⟨Z924,(R Z4811 u91 91),Z924,Z924⟩,⟨(R Z1866 u108 108),(R (R Z5432 u91 91) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2664 u116 116),(R Z6254 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4136 u84 84),(R Z7716 u116 116),(R Z298 u78 78)⟩,⟨(R Z1127 u118 118),(R (R Z5088 u84 84) u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2041,Z5545,Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6720,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,(R Z4327 u91 91),Z456,Z456⟩,⟨Z1447,(R Z5203 u90 90),Z1447,Z1447⟩,⟨Z2254,Z5680,Z2254,Z2254⟩,⟨Z3339,(R Z6867 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4568,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1736,(R Z5328 u90 90),Z1736,Z1736⟩,⟨(R Z2451 u127 127),(R Z5856 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z7023 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R (R Z7529 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z977,(R Z4832 u96 96),Z977,Z977⟩,⟨Z1919,(R Z5454 u91 91),Z1919,Z1919⟩,⟨(R u117 Z2761 117),(R Z6394 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4184 u84 84),(R (R Z7752 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5110 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),(R Z5586 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3029 57),Z6748,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z520,Z4403,Z520,Z520⟩,⟨(R Z1496 u125 125),(R Z5235 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z5711,Z2310,Z2310⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z754 u80 80),Z4655,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1757,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1757,Z1757⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6022 u116 116),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3632,(R Z7124 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z162,Z3874,(R (R Z7593 u28 28) u108 108),Z162⟩,⟨(R u117 Z1056 117),Z4863,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R (R Z5487 u91 91) u127 127),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6542 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R Z7787 u108 108),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5133 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5609 u96 96),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6807,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z575,(R Z4448 u96 96),Z575,Z575⟩,⟨Z1579,Z5263,Z1579,Z1579⟩,⟨(R Z2347 u125 125),(R Z5746 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,Z6925,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z4731 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),(R Z5374 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2572,Z6075,Z2572,Z2572⟩,⟨Z3677,(R Z7178 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7322 u28 28),(R u65 Z20 65)⟩,⟨Z887,(R Z4791 u90 90),Z887,Z887⟩,⟨Z1832,(R (R Z5417 u90 90) u127 127),Z1832,Z1832⟩,⟨Z2635,Z6150,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4021,(R Z7680 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R (R Z5072 u84 84) u127 127),Z1104,Z1104⟩,⟨(R u7 Z1997 7),Z5521,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),Z6654,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4295 u90 90),(R Z7832 u116 116),(R u65 Z424 65)⟩,⟨Z1358,(R Z5178 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2230 107),Z5653,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3235 u64 64),Z6848,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4515,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5313 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2411,Z5826,Z2411,Z2411⟩,⟨Z3545,(R Z6998 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R Z7381 u116 116),(R u1 Z38 1)⟩,⟨Z940,Z4815,Z940,Z940⟩,⟨Z1871,(R (R Z5437 u91 91) u96 96),Z1871,Z1871⟩,⟨Z2670,(R Z6277 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z308 7),(R Z4152 u84 84),(R Z7736 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),Z5559,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2965,(R Z6729 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4347 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5209 u91 91) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2258,(R Z5686 u127 127),Z2258,Z2258⟩,⟨Z3353,(R Z6874 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5334 u90 90),Z1741,Z1741⟩,⟨(R u16 Z2461 16),Z5954,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3589,(R Z7043 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R Z7550 u116 116),(R u65 Z71 65)⟩,⟨Z986,Z4839,Z986,Z986⟩,⟨Z1928,(R Z5459 u91 91),Z1928,Z1928⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6434 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4195 u91 91),(R (R Z7761 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5116 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2076 120),(R Z5591 u96 96),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6757,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4421 u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1535 126),(R Z5242 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2320,Z5726,Z2320,Z2320⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4670 u127 127),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1761,(R Z5356 u90 90),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6038,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3642,(R Z7132 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z166,Z3878,(R Z7603 u116 116),Z166⟩,⟨(R u117 Z1067 117),(R Z4882 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R (R Z5493 u91 91) u127 127),Z1968,Z1968⟩,⟨(R u120 Z2858 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4262 u90 90) u96 96),Z7797,(R u7 Z344 7)⟩,⟨Z1235,(R Z5141 u84 84),Z1235,Z1235⟩,⟨Z2140,(R Z5615 u96 96),Z2140,Z2140⟩,⟨(R u62 Z3182 62),(R Z6814 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4463 u96 96),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5271,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z5766,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3475,Z6960,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),(R Z4756 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R Z5380 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2581,(R Z6087 u108 108),Z2581,Z2581⟩,⟨Z3692,(R Z7217 u28 28),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7258,(R u1 Z5 1)⟩,⟨Z859,(R Z4766 u84 84),Z859,Z859⟩,⟨Z1821,(R Z5395 u90 90),Z1821,Z1821⟩,⟨Z2596,Z6106,Z2596,Z2596⟩⟩,⟨⟨(R Z190 u84 84),Z3883,(R (R Z7628 u108 108) u116 116),(R Z190 u84 84)⟩,⟨Z1080,Z4892,Z1080,Z1080⟩,⟨(R Z1976 u118 118),(R (R Z5502 u91 91) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6590,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4271 u90 90),(R Z7808 u108 108),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R (R Z5631 u96 96) u127 127),Z2161,Z2161⟩,⟨(R u126 Z3202 126),Z6830,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4469,Z599,Z599⟩,⟨Z1659,(R Z5291 u127 127),Z1659,Z1659⟩,⟨(R u62 Z2365 62),(R Z5773 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z6969 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R Z7349 u108 108),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R Z4798 u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R Z5423 u91 91),Z1837,Z1837⟩,⟨Z2657,Z6178,Z2657,Z2657⟩⟩,⟨⟨Z286,(R Z4046 u127 127),Z7698,Z286⟩,⟨Z1113,(R (R Z5078 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R Z5531 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R (R Z4311 u90 90) u127 127),Z436,Z436⟩,⟨(R Z1365 u28 28),(R (R Z5192 u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5661,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3319,Z6855,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4547,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1712,(R (R Z5319 u90 90) u91 91),Z1712,Z1712⟩,⟨(R Z2427 u43 43),Z5838,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3551,(R Z7007 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7494,(R u1 Z44 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4824,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1899,(R Z5444 u91 91),Z1899,Z1899⟩,⟨Z2681,Z6366,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),(R Z4166 u84 84),(R Z7741 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),Z5570,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4379,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1479,(R Z5216 u91 91),Z1479,Z1479⟩,⟨(R Z2264 u43 43),Z5693,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,(R Z6883 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z4643,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R (R Z5341 u90 90) u96 96),Z1750,Z1750⟩,⟨Z2482,Z5986,Z2482,Z2482⟩,⟨Z3609,(R Z7091 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z4849,Z1044,Z1044⟩,⟨Z1945,(R Z5468 u91 91),Z1945,Z1945⟩,⟨(R u62 Z2792 62),Z6498,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4215,(R (R Z7768 u28 28) u116 116),(R u71 Z333 71)⟩,⟨Z1184,(R (R Z5122 u84 84) u96 96),Z1184,Z1184⟩,⟨(R u57 Z2102 57),(R Z5598 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6775 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4431 u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1558,Z5251,Z1558,Z1558⟩,⟨Z2334,Z5733,Z2334,Z2334⟩,⟨Z3446,Z6900,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z777 16),Z4688,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1771,(R Z5363 u90 90),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6055,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7148 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,Z7273,(R u1 Z13 1)⟩,⟨Z875,Z4777,Z875,Z875⟩,⟨Z1825,(R Z5401 u90 90),Z1825,Z1825⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6130 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3986 u90 90),(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1092,(R (R Z5060 u84 84) u96 96),Z1092,Z1092⟩,⟨(R u7 Z1986 7),(R Z5511 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6614 u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4283 u90 90),(R Z7821 u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5165 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2183 u108 108),(R (R Z5637 u96 96) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),(R Z6839 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,Z4495,Z625,Z625⟩,⟨(R u1 Z1674 1),(R Z5297 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2380 126),Z5781,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R Z6990 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7358 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z917,(R Z4803 u91 91),Z917,Z917⟩,⟨Z1851,(R Z5429 u91 91),Z1851,Z1851⟩,⟨(R Z2661 u116 116),(R Z6218 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4127 u84 84) u90 90),Z7712,(R Z295 u78 78)⟩,⟨(R Z1124 u118 118),(R (R Z5083 u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5541 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6714,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4319 u91 91) u96 96),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5197 u90 90),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5667,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3326,(R Z6861 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4564,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1729,(R (R Z5325 u90 90) u91 91),Z1729,Z1729⟩,⟨(R u107 Z2434 107),(R Z5846 u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,(R Z7018 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z973,(R Z4828 u96 96),Z973,Z973⟩,⟨(R u117 Z1909 117),(R Z5449 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2692 u56 56),Z6382,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4171 u84 84),(R Z7749 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5107 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R Z5576 u127 127),Z2069,Z2069⟩,⟨(R u57 Z3019 57),(R Z6744 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4395,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1487,Z5228,Z1487,Z1487⟩,⟨Z2268,(R Z5701 u127 127),Z2268,Z2268⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4652,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R (R Z5346 u90 90) u96 96),Z1754,Z1754⟩,⟨(R (R Z2503 u80 80) u108 108),Z6002,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3616,(R Z7105 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z4860,Z1051,Z1051⟩,⟨Z1951,(R Z5482 u91 91),Z1951,Z1951⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6526 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4234,Z7777,(R u7 Z337 7)⟩,⟨Z1203,(R Z5128 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2119 121),(R Z5603 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),(R Z6796 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u16 Z559 16),(R Z4443 u96 96),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1566,(R Z5257 u127 127),Z1566,Z1566⟩,⟨(R Z2344 u125 125),Z5741,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,(R Z6913 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z5368 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2561,Z6070,Z2561,Z2561⟩,⟨Z3671,(R Z7159 u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R Z7310 u28 28),(R u1 Z17 1)⟩,⟨Z882,(R Z4787 u90 90),Z882,Z882⟩,⟨Z1829,(R (R Z5407 u90 90) u127 127),Z1829,Z1829⟩,⟨Z2623,Z6139,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4006,Z7667,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5067 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5516 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6634,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4290 u90 90),(R Z7827 u108 108),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5173 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2188 u108 108),(R Z5645 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3232 u64 64),(R (R Z6844 u28 28) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,(R Z4509 u127 127),Z644,Z644⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z5818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,(R Z6995 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z7377,Z35⟩,⟨Z926,(R (R Z4812 u91 91) u127 127),Z926,Z926⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5433 u91 91) u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2665,Z6257,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4147 u84 84),(R Z7725 u116 116),(R u7 Z304 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5089 u84 84) u91 91) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2052,Z5546,Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z6721 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4331 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1459,(R Z5206 u90 90),Z1459,Z1459⟩,⟨Z2255,Z5681,Z2255,Z2255⟩,⟨Z3341,Z6868,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4570,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1738,(R Z5329 u90 90),Z1738,Z1738⟩,⟨Z2454,(R Z5862 u127 127),Z2454,Z2454⟩,⟨Z3574,(R Z7029 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R Z7537 u116 116),(R u65 Z68 65)⟩,⟨Z980,(R Z4836 u96 96),Z980,Z980⟩,⟨Z1924,(R Z5456 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2764 117),Z6398,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4187 u84 84) u127 127),(R Z7753 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5113 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2073 120),(R Z5587 u96 96),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3031 57),(R Z6754 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4413,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1497 u125 125),(R Z5237 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2316,Z5715,Z2316,Z2316⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4666,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1758,(R Z5352 u90 90),Z1758,Z1758⟩,⟨Z2507,Z6029,Z2507,Z2507⟩,⟨Z3633,(R Z7126 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7594 u28 28),Z163⟩,⟨(R u117 Z1058 117),Z4866,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z5488 u91 91),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6546 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4255 u90 90) u91 91),(R Z7789 u116 116),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R Z5136 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),(R Z5610 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z580,(R Z4451 u96 96),Z580,Z580⟩,⟨(R (R Z1600 u91 91) u96 96),Z5266,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2348,(R Z5752 u127 127),Z2348,Z2348⟩,⟨Z3469,Z6926,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4751 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z5375 u90 90),Z1797,Z1797⟩,⟨Z2573,Z6078,Z2573,Z2573⟩,⟨Z3689,Z7179,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7325,(R u65 Z21 65)⟩,⟨Z897,(R Z4792 u90 90),Z897,Z897⟩,⟨Z1833,(R (R Z5418 u91 91) u96 96),Z1833,Z1833⟩,⟨Z2651,(R Z6154 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z247,Z4022,(R Z7688 u28 28),Z247⟩,⟨Z1105,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z6666 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4305 u90 90),(R (R Z7838 u108 108) u116 116),(R u65 Z427 65)⟩,⟨Z1360,(R Z5181 u84 84),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z5655,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6849,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4531,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1701 65),(R (R (R Z5314 u90 90) u91 91) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2415,(R Z5827 u127 127),Z2415,Z2415⟩,⟨Z3546,(R (R Z6999 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R Z7384 u108 108),(R u1 Z39 1)⟩,⟨Z942,Z4816,Z942,Z942⟩,⟨Z1876,(R (R Z5438 u91 91) u96 96),Z1876,Z1876⟩,⟨Z2674,(R Z6286 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),(R Z4159 u84 84),(R (R Z7737 u28 28) u108 108),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u56 56),Z5561,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6731,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4362 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1471 u30 30),(R Z5211 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2259,Z5687,Z2259,Z2259⟩,⟨Z3355,(R Z6876 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5335 u90 90),Z1743,Z1743⟩,⟨(R u16 Z2463 16),Z5958,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3591,(R Z7049 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3837,(R (R Z7562 u108 108) u116 116),Z88⟩,⟨Z989,Z4842,Z989,Z989⟩,⟨Z1931,(R Z5462 u91 91),Z1931,Z1931⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6442 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4199,(R Z7762 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5117 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,(R Z5592 u96 96),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6759,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z546,(R Z4423 u96 96),Z546,Z546⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5245 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2323,Z5727,Z2323,Z2323⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4674,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1762,(R Z5357 u90 90),Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6039,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R (R Z7133 u28 28) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z178,Z3879,Z7605,Z178⟩,⟨Z1070,Z4883,Z1070,Z1070⟩,⟨(R Z1971 u118 118),(R Z5494 u91 91),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2912 120),(R (R Z6563 u28 28) u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4263 u90 90) u96 96),(R Z7799 u108 108),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5142 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,(R (R Z5616 u96 96) u127 127),Z2149,Z2149⟩,⟨(R u62 Z3188 62),(R Z6816 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4464 u96 96),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5275,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5767 u127 127),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3489,(R Z6961 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z4757 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5381 u90 90) u127 127),Z1814,Z1814⟩,⟨Z2582,Z6090,Z2582,Z2582⟩,⟨Z3694,Z7218,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7261 u108 108),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4767 u84 84) u127 127),Z864,Z864⟩,⟨Z1822,(R (R Z5396 u90 90) u127 127),Z1822,Z1822⟩,⟨(R (R Z2607 u116 116) u118 118),Z6114,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z191 u84 84),Z3885,Z7636,(R Z191 u84 84)⟩,⟨Z1082,Z4896,Z1082,Z1082⟩,⟨Z1977,(R (R Z5508 u91 91) u127 127),Z1977,Z1977⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6594 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4274 u90 90),(R Z7810 u116 116),(R u71 Z370 71)⟩,⟨(R u57 Z1251 57),(R Z5152 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2162,(R Z5632 u96 96),Z2162,Z2162⟩,⟨(R u126 Z3203 126),Z6832,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4471,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1663 1),Z5292,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5774,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3505,(R Z6978 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7353 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4799 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R Z5424 u91 91),Z1838,Z1838⟩,⟨Z2658,Z6190,Z2658,Z2658⟩⟩,⟨⟨Z289,(R Z4123 u84 84),(R Z7703 u116 116),Z289⟩,⟨Z1114,(R (R Z5080 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5532,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z6702 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4315 u91 91),Z440,Z440⟩,⟨(R Z1366 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5662 u127 127),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3322,Z6856,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z659 14),Z4548,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1723,(R (R Z5320 u90 90) u91 91),Z1723,Z1723⟩,⟨(R u107 Z2428 107),Z5841,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3563,Z7009,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7499 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4825 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1902,(R Z5446 u91 91),Z1902,Z1902⟩,⟨Z2682,Z6370,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z317 7),(R Z4167 u84 84),(R Z7742 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5102 u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2064 120),(R Z5571 u127 127),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6740,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4383,Z493,Z493⟩,⟨Z1481,(R Z5220 u91 91),Z1481,Z1481⟩,⟨(R Z2265 u43 43),Z5696,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4649,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R (R Z5342 u90 90) u96 96),Z1751,Z1751⟩,⟨Z2488,(R Z5990 u28 28),Z2488,Z2488⟩,⟨Z3610,Z7096,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R Z7586 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),Z4852,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1946,(R Z5471 u91 91),Z1946,Z1946⟩,⟨Z2825,Z6502,Z2825,Z2825⟩⟩,⟨⟨Z334,Z4223,Z7769,Z334⟩,⟨Z1187,(R (R Z5125 u84 84) u96 96),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5600 u96 96),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6777 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z553 16),(R Z4432 u96 96),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1560,Z5252,Z1560,Z1560⟩,⟨Z2336,Z5736,Z2336,Z2336⟩,⟨Z3449,Z6906,Z3449,Z3449⟩⟩,⟨⟨(R u16 Z783 16),(R Z4691 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1787 u43 43),(R Z5365 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6062 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3661,(R Z7154 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7274 u108 108),(R u1 Z14 1)⟩,⟨Z877,Z4782,Z877,Z877⟩,⟨Z1826,(R (R Z5402 u90 90) u127 127),Z1826,Z1826⟩,⟨Z2613,(R Z6131 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3988 u90 90),(R Z7649 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5062 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5513 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6618,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4285 u90 90),(R Z7823 u108 108),(R u1 Z396 1)⟩,⟨Z1296,(R Z5170 u84 84),Z1296,Z1296⟩,⟨(R Z2185 u108 108),(R Z5638 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6840 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z637,Z4505,Z637,Z637⟩,⟨(R u1 Z1675 1),Z5298,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2382 126),(R Z5782 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,(R Z6992 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R (R Z7360 u28 28) u116 116),(R u65 Z32 65)⟩,⟨Z919,(R Z4806 u91 91),Z919,Z919⟩,⟨Z1857,(R (R Z5430 u91 91) u127 127),Z1857,Z1857⟩,⟨(R Z2662 u116 116),(R Z6226 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z296,(R (R Z4131 u84 84) u91 91),Z7713,Z296⟩,⟨(R Z1125 u118 118),(R (R Z5086 u84 84) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z5543,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6715,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4320 u91 91) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5201 u90 90),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R u107 Z2241 107),Z5670,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,Z6864,Z3328,Z3328⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4566,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1734,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1734,Z1734⟩,⟨(R u107 Z2438 107),(R Z5852 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z7020 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R Z7522 u28 28),(R u65 Z65 65)⟩,⟨Z974,(R Z4830 u96 96),Z974,Z974⟩,⟨(R u117 Z1911 117),(R Z5452 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2757 117),(R Z6386 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R (R Z7750 u28 28) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5108 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2070 120),Z5579,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3020 57),Z6745,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4396,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1490,Z5233,Z1490,Z1490⟩,⟨Z2295,(R Z5707 u127 127),Z2295,Z2295⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4653,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R (R Z5347 u90 90) u96 96),Z1755,Z1755⟩,⟨(R Z2504 u80 80),Z6010,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3619,(R Z7114 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7591 u28 28),Z141⟩,⟨(R u117 Z1053 117),Z4861,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z5483 u91 91),Z1954,Z1954⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6534 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4235,(R Z7778 u108 108),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z5131 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5606 u96 96),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6802 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u16 Z564 16),(R Z4446 u96 96),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1571,Z5258,Z1571,Z1571⟩,⟨(R Z2345 u125 125),(R Z5742 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3455,(R Z6922 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z823 1),(R Z4707 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5371 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2566,Z6071,Z2566,Z2566⟩,⟨Z3672,(R (R Z7168 u108 108) u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7313,(R u1 Z18 1)⟩,⟨Z884,(R Z4788 u90 90),Z884,Z884⟩,⟨Z1830,(R Z5410 u90 90),Z1830,Z1830⟩,⟨Z2632,Z6142,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4010,Z7668,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5068 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5519 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),(R Z6638 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4291 u90 90),(R (R Z7828 u108 108) u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5176 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R (R Z5646 u96 96) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3233 u64 64),(R Z6845 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4511 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5306 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z5821,Z2401,Z2401⟩,⟨Z3531,(R Z6996 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,Z7378,(R u1 Z36 1)⟩,⟨Z935,(R Z4813 u96 96),Z935,Z935⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5435 u91 91) u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2668,Z6262,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R (R Z7728 u108 108) u116 116),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5090 u84 84) u91 91),Z1129,Z1129⟩,⟨(R Z2053 u56 56),Z5549,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6724,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4339 u91 91),Z470,Z470⟩,⟨Z1461,(R (R Z5207 u90 90) u127 127),Z1461,Z1461⟩,⟨Z2256,Z5682,Z2256,Z2256⟩,⟨Z3351,(R Z6870 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4571,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1739,(R Z5330 u90 90),Z1739,Z1739⟩,⟨(R u16 Z2458 16),(R Z5868 u127 127),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3575,(R (R Z7032 u108 108) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7547,(R u65 Z69 65)⟩,⟨Z982,(R (R Z4837 u96 96) u127 127),Z982,Z982⟩,⟨Z1925,(R Z5457 u91 91),Z1925,Z1925⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6406,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4191 u90 90),(R Z7754 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z5588 u96 96),Z2074,Z2074⟩,⟨(R u57 Z3033 57),Z6755,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4415,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1498 u125 125),(R Z5239 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2318,(R Z5716 u127 127),Z2318,Z2318⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4667,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1759,(R Z5353 u90 90),Z1759,Z1759⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z7128 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3876,(R (R Z7595 u28 28) u116 116),Z164⟩,⟨(R u117 Z1062 117),(R Z4867 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z5489 u91 91),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6550 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4259 u90 90),(R (R Z7792 u108 108) u116 116),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u120 Z1224 120),(R (R Z5137 u84 84) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z5611 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6809,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z586,(R Z4461 u96 96),Z586,Z586⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5267 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u62 Z2351 62),Z5761,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,(R Z6928 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4753 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R Z5376 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2576,Z6082,Z2576,Z2576⟩,⟨Z3690,Z7181,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R Z7328 u108 108),(R u65 Z22 65)⟩,⟨Z909,(R Z4793 u90 90),Z909,Z909⟩,⟨Z1834,(R Z5419 u91 91),Z1834,Z1834⟩,⟨Z2652,Z6158,Z2652,Z2652⟩⟩,⟨⟨(R u14 Z267 14),Z4026,(R Z7690 u28 28),(R u14 Z267 14)⟩,⟨Z1107,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z5525,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6678,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4306 u90 90),(R (R Z7844 u108 108) u116 116),(R u65 Z428 65)⟩,⟨(R Z1362 u28 28),(R (R Z5182 u84 84) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2233 107),Z5656,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),Z6851,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,Z4532,Z651,Z651⟩,⟨(R u65 Z1703 65),(R (R Z5315 u90 90) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2417,Z5830,Z2417,Z2417⟩,⟨Z3547,Z7002,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R (R Z7393 u108 108) u116 116),(R u1 Z41 1)⟩,⟨Z943,Z4818,Z943,Z943⟩,⟨Z1893,(R (R Z5441 u91 91) u96 96),Z1893,Z1893⟩,⟨Z2675,Z6350,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z310 7),(R Z4161 u84 84),(R Z7738 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R Z5565 u127 127),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6732,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4368 u91 91) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5212 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2260,Z5688,Z2260,Z2260⟩,⟨Z3357,(R Z6878 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4621,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5338 u90 90),Z1744,Z1744⟩,⟨(R u16 Z2467 16),Z5962,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3593,(R Z7058 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z994 u28 28),Z4844,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1934,(R (R Z5463 u91 91) u127 127),Z1934,Z1934⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6454 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4200,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5119 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5593 u96 96),Z2083,Z2083⟩,⟨Z3071,(R Z6760 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u16 Z547 16),(R Z4424 u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1553,(R (R Z5246 u96 96) u127 127),Z1553,Z1553⟩,⟨Z2325,Z5730,Z2325,Z2325⟩,⟨Z3430,(R Z6897 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4675,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1763,(R Z5358 u90 90),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R Z7134 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z185,Z3880,Z7613,Z185⟩,⟨Z1076,Z4887,Z1076,Z1076⟩,⟨(R Z1973 u118 118),(R Z5497 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2913 120),Z6570,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4265 u90 90),Z7800,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5143 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5625 u96 96),Z2151,Z2151⟩,⟨(R u62 Z3191 62),Z6817,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4466 u96 96) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5276 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2360 62),Z5768,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,Z6962,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z853 65),(R Z4758 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5390 u90 90),Z1818,Z1818⟩,⟨Z2584,Z6091,Z2584,Z2584⟩,⟨Z3696,(R Z7228 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7264,(R u1 Z7 1)⟩,⟨Z866,Z4772,Z866,Z866⟩,⟨Z1823,(R Z5397 u90 90),Z1823,Z1823⟩,⟨(R (R Z2608 u116 116) u118 118),Z6115,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z192 u84 84),Z3886,(R Z7643 u28 28),(R Z192 u84 84)⟩,⟨Z1083,(R Z4903 u127 127),Z1083,Z1083⟩,⟨(R u7 Z1981 7),(R Z5509 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6602,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4275 u90 90),(R Z7812 u108 108),(R Z386 u80 80)⟩,⟨(R u121 Z1279 121),(R Z5155 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z5633 u96 96),Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z6835 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4485,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1666 1),Z5293,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5777,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3506,Z6985,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R Z7354 u28 28),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z4800 u91 91) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1845,(R Z5425 u91 91),Z1845,Z1845⟩,⟨Z2659,(R Z6194 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z292,(R (R Z4125 u84 84) u90 90),Z7704,Z292⟩,⟨Z1116,(R (R Z5081 u84 84) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z5535,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6710 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4316 u91 91),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R Z5195 u90 90) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5665,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3323,Z6858,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4562,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1724,(R (R Z5321 u90 90) u91 91),Z1724,Z1724⟩,⟨Z2429,(R Z5842 u127 127),Z2429,Z2429⟩,⟨Z3564,Z7016,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R Z7512 u28 28),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),(R Z4826 u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5447 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,Z6374,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5104 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,Z5572,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6741,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4391,Z514,Z514⟩,⟨Z1484,(R (R Z5221 u91 91) u127 127),Z1484,Z1484⟩,⟨(R Z2266 u43 43),(R Z5697 u127 127),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4650,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R (R Z5344 u90 90) u96 96),Z1752,Z1752⟩,⟨(R Z2501 u108 108),Z5994,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3613,(R Z7097 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u53 53),Z4857,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1949,(R (R Z5472 u91 91) u127 127),Z1949,Z1949⟩,⟨Z2842,(R Z6518 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),Z4231,(R Z7772 u108 108),(R u7 Z335 7)⟩,⟨Z1193,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R Z5601 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6793,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z555,(R Z4441 u96 96),Z555,Z555⟩,⟨Z1563,Z5253,Z1563,Z1563⟩,⟨Z2339,(R Z5737 u127 127),Z2339,Z2339⟩,⟨Z3451,(R Z6907 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z811,Z4702,Z811,Z811⟩,⟨Z1788,(R Z5366 u90 90),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6065,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3663,(R Z7156 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R Z7276 u116 116),(R u1 Z15 1)⟩,⟨Z878,(R Z4785 u90 90),Z878,Z878⟩,⟨Z1827,(R Z5403 u90 90),Z1827,Z1827⟩,⟨Z2619,Z6134,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3997 u96 96),(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5063 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5514 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z6622 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u90 90),Z7824,(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5171 u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2186 u108 108),(R Z5641 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3228,(R Z6841 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z638,Z4506,Z638,Z638⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),(R Z5788 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z6993 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R Z7366 u108 108),(R u65 Z33 65)⟩,⟨Z922,(R Z4807 u91 91),Z922,Z922⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5431 u91 91) u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2663 u116 116),Z6238,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4135 u84 84),(R Z7714 u108 108),(R Z297 u78 78)⟩,⟨(R Z1126 u118 118),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z5544,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6718,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4326 u91 91),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5202 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2253,(R Z5671 u127 127),Z2253,Z2253⟩,⟨Z3333,(R Z6865 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z705,Z4567,Z705,Z705⟩,⟨Z1735,(R (R Z5327 u90 90) u96 96),Z1735,Z1735⟩,⟨(R u107 Z2440 107),Z5855,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,Z7021,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z7528 u28 28),(R u65 Z66 65)⟩,⟨Z976,(R Z4831 u96 96),Z976,Z976⟩,⟨(R u117 Z1914 117),(R (R Z5453 u91 91) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2758 117),Z6390,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),(R Z7751 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5109 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z5580 u127 127),Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z6746 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4399,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1495 u125 125),(R Z5234 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2308,Z5710,Z2308,Z2308⟩,⟨Z3388,Z6890,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R (R Z5350 u90 90) u96 96),Z1756,Z1756⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6014 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3620,(R Z7118 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3873,(R Z7592 u28 28),Z161⟩,⟨Z1054,Z4862,Z1054,Z1054⟩,⟨Z1955,(R Z5486 u91 91),Z1955,Z1955⟩,⟨(R Z2850 u56 56),(R Z6538 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4247,(R Z7780 u116 116),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1206 u56 56),(R Z5132 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5607 u96 96) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6804 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z574,(R Z4447 u96 96),Z574,Z574⟩,⟨Z1574,Z5262,Z1574,Z1574⟩,⟨(R Z2346 u125 125),Z5745,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3456,Z6923,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z828 1),(R Z4730 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1792,(R (R Z5372 u90 90) u127 127),Z1792,Z1792⟩,⟨Z2567,Z6074,Z2567,Z2567⟩,⟨Z3675,(R Z7172 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7316 u108 108),(R u65 Z19 65)⟩,⟨Z885,(R Z4789 u90 90),Z885,Z885⟩,⟨Z1831,(R (R Z5411 u90 90) u127 127),Z1831,Z1831⟩,⟨Z2634,Z6146,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4012,(R Z7671 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5071 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R (R Z5520 u96 96) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R Z6646 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4292 u90 90),(R Z7829 u108 108),(R u65 Z422 65)⟩,⟨Z1353,(R (R Z5177 u84 84) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R (R Z5652 u96 96) u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3234 u64 64),(R (R Z6846 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4512 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1698 65),(R Z5312 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,(R Z5822 u127 127),Z2404,Z2404⟩,⟨Z3534,(R (R Z6997 u28 28) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R Z7379 u108 108),(R u1 Z37 1)⟩,⟨Z938,Z4814,Z938,Z938⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5436 u91 91) u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2669,Z6274,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),(R Z4151 u84 84),(R Z7734 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z5091 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),(R Z5550 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6727 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z481,(R Z4342 u91 91),Z481,Z481⟩,⟨(R Z1469 u30 30),(R Z5208 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2257,Z5685,Z2257,Z2257⟩,⟨Z3352,(R Z6872 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4582,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1740,(R Z5333 u90 90),Z1740,Z1740⟩,⟨Z2459,Z5923,Z2459,Z2459⟩,⟨Z3579,(R Z7033 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R Z7548 u108 108),(R u65 Z70 65)⟩,⟨Z983,Z4838,Z983,Z983⟩,⟨Z1927,(R Z5458 u91 91),Z1927,Z1927⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6410 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4194 u91 91),(R (R Z7757 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2075 120),(R Z5590 u96 96),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4420 u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),(R Z5241 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2319,Z5725,Z2319,Z2319⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4668,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1760,(R Z5355 u90 90),Z1760,Z1760⟩,⟨(R u121 Z2535 121),Z6031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7130 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z165,Z3877,(R Z7596 u28 28),Z165⟩,⟨(R u117 Z1064 117),Z4881,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z5492 u91 91),Z1965,Z1965⟩,⟨(R u120 Z2857 120),(R (R Z6554 u28 28) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4260 u90 90),(R Z7793 u108 108),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5138 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2136,(R Z5612 u96 96),Z2136,Z2136⟩,⟨(R u62 Z3181 62),Z6811,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4462 u96 96),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5270,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u62 Z2354 62),Z5762,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,(R Z6955 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4755 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R Z5377 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2579,(R Z6086 u108 108),Z2579,Z2579⟩,⟨Z3691,(R Z7184 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,Z7336,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4794 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z5420 u91 91),Z1835,Z1835⟩,⟨Z2655,(R Z6162 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z270,Z4030,(R (R Z7693 u28 28) u108 108),Z270⟩,⟨Z1108,(R (R Z5076 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5526,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R Z6682 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4307 u90 90),(R (R Z7851 u108 108) u116 116),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5185 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2234 107),Z5657,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6852 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4534,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1704 65),(R (R Z5316 u90 90) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2423 u43 43),(R Z5831 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3548,Z7004,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7490,(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4819,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1894 u53 53),(R (R (R Z5442 u91 91) u96 96) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2676,Z6358,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R (R Z7739 u28 28) u116 116),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5566,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6735,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4370 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1476,(R Z5214 u91 91),Z1476,Z1476⟩,⟨Z2261,Z5691,Z2261,Z2261⟩,⟨Z3359,(R (R Z6879 u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5339 u90 90) u127 127),Z1746,Z1746⟩,⟨(R u16 Z2472 16),Z5974,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3595,Z7059,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u28 28),Z4847,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,(R Z5466 u91 91),Z1937,Z1937⟩,⟨(R u62 Z2789 62),(R Z6455 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4203 u96 96),(R (R Z7765 u28 28) u108 108),(R u71 Z331 71)⟩,⟨Z1177,(R (R Z5120 u84 84) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5596 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,(R Z6762 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z548,(R Z4427 u96 96),Z548,Z548⟩,⟨Z1554,Z5247,Z1554,Z1554⟩,⟨Z2330,(R Z5731 u127 127),Z2330,Z2330⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4676,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1764,(R Z5361 u90 90),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6047,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3647,(R (R Z7135 u28 28) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3881,(R Z7614 u108 108),(R Z188 u84 84)⟩,⟨Z1077,(R Z4888 u127 127),Z1077,Z1077⟩,⟨(R Z1974 u118 118),(R (R Z5498 u91 91) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2914 120),Z6582,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4267 u90 90),(R Z7801 u116 116),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z5146 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2157,(R Z5626 u96 96),Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6825 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4467 u96 96) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u16 Z1614 16),Z5285,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 Z2362 62),Z5769,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,Z6964,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z854 65),(R Z4761 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5391 u90 90),Z1819,Z1819⟩,⟨Z2585,(R Z6094 u116 116),Z2585,Z2585⟩,⟨Z3708,(R (R Z7253 u28 28) u108 108),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38905 ok38905)
