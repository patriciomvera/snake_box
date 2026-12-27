import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s28337 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379472332187444281368) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 9150611991234194735176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 828743704423596040) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 891806189405732906) (lf 3293449) (lf 3293449))) (node (node (lf 7379382255801213173892) (lf 737320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11215908654132681310224) (lf 1103466580228128776) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 14161240211) (lf 8412724198492798189612) (lf 14161240211) (lf 14161240211)) (node (lf 17114325179) (lf 1103490770423824406) (lf 17114325179) (lf 17114325179)) (node (lf 125909316706469) (lf 693635713857699860) (lf 125909316706469) (lf 125909316706469)) (lf 3391869)) (node (node (lf 253979) (lf 128657893703776) (lf 253979) (lf 253979)) (node (lf 15503777987) (lf 16442392624) (lf 15503777987) (lf 15503777987)) (node (lf 2056419) (lf 7305649328194964455450) (lf 2056419) (lf 2056419)) (lf 12885426187))) (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 1144026463994593356) (lf 129204361732267) (lf 129204361732267)) (node (lf 1008919579920498832) (lf 6051225685288554807304) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3293463) (lf 108859033698352) (lf 3293463) (lf 3293463))) (node (node (lf 112711552868493) (lf 954875276826345512) (lf 112711552868493) (lf 112711552868493)) (node (lf 12013854871) (lf 134699301928968) (lf 12013854871) (lf 12013854871)) (node (lf 761933) (lf 828747003226963980) (lf 761933) (lf 761933)) (lf 3490133)) (node (node (lf 10256524826167014998022) (lf 12482986042) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 84670247796762) (lf 5033730115) (lf 5033730115)) (node (lf 1892553) (lf 7453250299084138692628) (lf 1892553) (lf 1892553)) (lf 774702701744422923)) (node (node (lf 999903581552459926) (lf 8486367067296275890234) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495625) (lf 1130514569895690302) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 855768597501820954) (lf 2039929) (lf 2039929)) (lf 15435874315))) (node (node (node (lf 2483134469) (lf 7822338305145354944536) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 9150611997831264501844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400518164) (lf 7305658325498614562824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326247) (lf 7453376426261984362564) (lf 3326247) (lf 3326247))) (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (node (lf 32439015923739) (lf 76973666074636) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862863) (lf 891789696731316236) (lf 140202833862863) (lf 140202833862863)) (lf 3514795)) (node (node (lf 1677893641) (lf 139650862661696) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 137999716040740) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176132714901618730) (lf 7305793440084505690132) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 94567060045864)) (node (node (lf 6644129827) (lf 900825484630753344) (lf 6644129827) (lf 6644129827)) (node (lf 1053954476615417994) (lf 1130514570432561222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1711434936395595868) (lf 891802890870849572) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1144019866924613639))) (node (node (node (lf 73735) (lf 9371972893730832941080) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 9150639028225121796196) (lf 7449485359) (lf 7449485359)) (node (lf 122059885166742) (lf 101164197462024) (lf 122059885166742) (lf 122059885166742)) (lf 3309873)) (node (node (lf 139273) (lf 8633977040986658373676) (lf 139273) (lf 139273)) (node (lf 105565801365676) (lf 1103472078591655956) (lf 105565801365676) (lf 105565801365676)) (node (lf 15369789635) (lf 7010438369321756573716) (lf 15369789635) (lf 15369789635)) (lf 3309935)) (node (node (lf 3959644179) (lf 136353133035596) (lf 3959644179) (lf 3959644179)) (node (lf 125907840311429) (lf 138001058709546) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503516619794991923246) (lf 747680004737122326) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136347495235595)) (node (node (lf 125905692565637) (lf 9372062987713613070400) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931085) (lf 5682227753418909384712) (lf 13758931085) (lf 13758931085)) (node (lf 17114808510) (lf 891803990382477350) (lf 17114808510) (lf 17114808510)) (lf 128652189450330)))) (node (node (node (node (lf 155659) (lf 9371720692151699734552) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 9371999941716876279880) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695945) (lf 7453151213295266594824) (lf 1695945) (lf 1695945)) (node (lf 3244301) (lf 882798991359115306) (lf 3244301) (lf 3244301))) (node (node (lf 1138699) (lf 17046683688) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 1103473177297993736) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 666609713886167052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457353)) (node (node (lf 5704425491) (lf 8634103141776224976940) (lf 5704425491) (lf 5704425491)) (node (lf 17114325151) (lf 137998776336406) (lf 17114325151) (lf 17114325151)) (node (lf 61029808136231) (lf 6272640663966070390804) (lf 61029808136231) (lf 61029808136231)) (lf 3506557)) (node (node (lf 2080595991) (lf 128658162139236) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 16442572848) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 747682206444732442) (lf 1859763) (lf 1859763)) (lf 14228185172))) (node (node (node (lf 1335435) (lf 9150422813661565763608) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 8634103159368411021388) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 693629115311538184) (lf 14295916739) (lf 14295916739)) (node (lf 3391773) (lf 909835988728627270) (lf 3391773) (lf 3391773))) (node (node (lf 7527046280383705464964) (lf 126450683035688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101167016493206) (lf 137997836992520) (lf 101167016493206) (lf 101167016493206)) (node (lf 123160135106764) (lf 7453178237092054122508) (lf 123160135106764) (lf 123160135106764)) (lf 3342681)) (node (node (lf 10268893331) (lf 128655343566906) (lf 10268893331) (lf 10268893331)) (node (lf 6644392003) (lf 137999044952090) (lf 6644392003) (lf 6644392003)) (node (lf 16711983305) (lf 882786895388868628) (lf 16711983305) (lf 16711983305)) (lf 900803497418096664)) (node (node (lf 794649) (lf 8633995063081749282874) (lf 794649) (lf 794649)) (node (lf 50033081294923) (lf 138001460871230) (lf 50033081294923) (lf 50033081294923)) (node (lf 206716307144792) (lf 909811793030365210) (lf 206716307144792) (lf 206716307144792)) (lf 16644137080))) (node (node (node (lf 4630814725) (lf 8265096191712208519192) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 9150639019429028773972) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364884) (lf 7231889363602151653384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162411) (lf 999906875724726340) (lf 3162411) (lf 3162411))) (node (node (lf 1695883) (lf 136350985551916) (lf 1695883) (lf 1695883)) (node (lf 11585104749883086422042) (lf 1130507969470382092) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621381278) (lf 101164465717260) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3457381)) (node (node (lf 84122774184073) (lf 123158724870216) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926090784102505085681668) (lf 134702523793446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1126029114627145898) (lf 891794095985967124) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 327691)) (node (node (lf 15235063971) (lf 8633995066380284166208) (lf 15235063971) (lf 15235063971)) (node (lf 59928551710733) (lf 134703462858822) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007229) (lf 882806693040783396) (lf 2007229) (lf 2007229)) (lf 1008916276754251848))) (node (node (node (lf 1122439) (lf 837764092583575592) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 137998105485324) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 3522875)) (node (node (lf 1187981) (lf 8265060173910305767468) (lf 1187981) (lf 1187981)) (node (lf 11732417495893935505438) (lf 1103489670777962516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 675621315348185108) (lf 15504007331) (lf 15504007331)) (lf 3391859)) (node (node (lf 85232590957989897410068490) (lf 125358553464916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 1130514568553513002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974931) (lf 891795194289455126) (lf 974931) (lf 974931)) (lf 11543863340)) (node (node (lf 125355399856260) (lf 9150503904843137646664) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 630578717843881992) (lf 1695823) (lf 1695823)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847)) (lf 1117015862219309152)))) (node (node (node (node (lf 548883) (lf 112160387203096) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8412670172889455689804) (lf 1400875) (lf 1400875)) (node (lf 13758963857) (lf 6051207670890045292552) (lf 13758963857) (lf 13758963857)) (node (lf 3244303) (lf 107764488110128) (lf 3244303) (lf 3244303))) (node (node (lf 614411) (lf 1144016568389681192) (lf 614411) (lf 614411)) (node (lf 12819308723) (lf 137997836484616) (lf 12819308723) (lf 12819308723)) (node (lf 6241869909) (lf 7305577262904345001996) (lf 6241869909) (lf 6241869909)) (lf 3342667)) (node (node (lf 83572884127876) (lf 9371981911925203976236) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028272) (lf 1130494776270176282) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 7305658332095684329492) (lf 15504007335) (lf 15504007335)) (lf 3408255)) (node (node (lf 6375596055) (lf 136354877866086) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665352) (lf 134703463465030) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 958565) (lf 101165404913690) (lf 958565) (lf 958565)) (lf 737291))) (node (node (node (lf 1597603) (lf 9371810764144247308312) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 9150639015030982262860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 828752500516749320) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 111063023337546) (lf 3277089) (lf 3277089))) (node (node (lf 253963) (lf 1117021358502264872) (lf 253963) (lf 253963)) (node (lf 16711688377) (lf 1130485979237498892) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 738667310608580620) (lf 69825364451359) (lf 69825364451359)) (lf 3473755)) (node (node (lf 1302679) (lf 112163071557696) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 134701180649508) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084363) (lf 81371242823700) (lf 61030211084363) (lf 61030211084363)) (lf 954846689523597323)) (node (node (lf 4362280977) (lf 1035930175722438714) (lf 4362280977) (lf 4362280977)) (node (lf 99740291179273090748661770) (lf 1130514570298343492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007723) (lf 7231871364596804927524) (lf 1007723) (lf 1007723)) (lf 102263910252602))) (node (node (node (lf 13221568645) (lf 9371900836136794882072) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 1144040757645852762) (lf 95119165653132) (lf 95119165653132)) (node (lf 14967005383) (lf 882780298319101960) (lf 14967005383) (lf 14967005383)) (node (lf 3309867) (lf 909835983762571334) (lf 3309867) (lf 3309867))) (node (node (lf 1433759) (lf 9371783753541599313964) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 1130512367516958732) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321437) (lf 7453376395475658784780) (lf 15101321437) (lf 15101321437)) (lf 3424615)) (node (node (lf 828746454143238280) (lf 136352864600136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840311491) (lf 1103490771497566246) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 7010456384819777716246) (lf 7315693645) (lf 7315693645)) (lf 112159246352424)) (node (node (lf 12013887651) (lf 9150539929242110165056) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285601153036) (lf 1130525565817438282) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826975227999) (lf 882795692824231972) (lf 69826975227999) (lf 69826975227999)) (lf 112159514902604))) (node (node (node (lf 1122313) (lf 1026915279751708712) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 138003608412254) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 7453376393276635529224) (lf 53332287234073) (lf 53332287234073)) (lf 3408193)) (node (node (lf 1812111379) (lf 9371864818334892130348) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117051) (lf 1130488178931875862) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 693635709696950292) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 837756402512576650) (lf 139652204838996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630151028807) (lf 138000118693930) (lf 56630151028807) (lf 56630151028807)) (node (lf 811091) (lf 101165136805910) (lf 811091) (lf 811091)) (lf 1053936879865249836)) (node (node (lf 10846892702916925472774) (lf 8634031099575349706824) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 101166210727974) (lf 3350935) (lf 3350935)) (lf 1117021359777448042)))) (node (node (node (node (lf 1138821) (lf 125354526933016) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 9371900864724097204300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843401) (lf 7231799291609604079624) (lf 1843401) (lf 1843401)) (node (lf 3162391) (lf 107758045659184) (lf 3162391) (lf 3162391))) (node (node (lf 1663115) (lf 109957203165224) (lf 1663115) (lf 1663115)) (node (lf 12819308695) (lf 1130511267736879112) (lf 12819308695) (lf 12819308695)) (node (lf 6510321741) (lf 666609718046916620) (lf 6510321741) (lf 6510321741)) (lf 3375445)) (node (node (lf 116558232961156) (lf 105565599039546) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953567416) (lf 1130507970409906202) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 765693303735009300) (lf 1892581) (lf 1892581)) (lf 83571943604235)) (node (node (lf 14966579355) (lf 139654620758136) (lf 14966579355) (lf 14966579355)) (node (lf 1646791) (lf 16443179118) (lf 1646791) (lf 1646791)) (node (lf 2007253) (lf 855785094605422618) (lf 2007253) (lf 2007253)) (lf 15033171979))) (node (node (node (lf 1409359877) (lf 8265042148516679974936) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1144030862041104468) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 738665113061720072) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211559) (lf 7453376422963449479230) (lf 3211559) (lf 3211559))) (node (node (lf 81605370723245044590002182) (lf 109962706092076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 1130493675819008012) (lf 1531963) (lf 1531963)) (node (lf 12913288357382577569822) (lf 747674509863337996) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3318163)) (node (node (lf 48929945346069) (lf 125357211287616) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 1130514568150859812) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609034) (lf 101165002588180) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1026904284635267083)) (node (node (lf 2617548835) (lf 9371981919621785370682) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1130525565414785092) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056427) (lf 747687705479266340) (lf 2056427) (lf 2056427)) (lf 1144016568994218042))) (node (node (node (lf 11074183301) (lf 8486511163792654336024) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 9371972933313251541088) (lf 1433647) (lf 1433647)) (node (lf 14899888326) (lf 855785093397463048) (lf 14899888326) (lf 14899888326)) (node (lf 3522861) (lf 999910174259609674) (lf 3522861) (lf 3522861))) (node (node (lf 1187857) (lf 8633941012189639344172) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 1130525561656688652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181475939) (lf 5682272796012252938260) (lf 7181475939) (lf 7181475939)) (lf 3441003)) (node (node (lf 101165338640520) (lf 123158993305676) (lf 101165338640520) (lf 101165338640520)) (node (lf 125908377215173) (lf 137999850078246) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076833871) (lf 6125057705276382412822) (lf 61030076833871) (lf 61030076833871)) (lf 126450682626059)) (node (node (lf 55528357437477) (lf 8634085138372831739968) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832738507) (lf 16845226072) (lf 14832738507) (lf 14832738507)) (node (lf 14093884496544902529086) (lf 891802893555384356) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1117009264881107028))) (node (node (node (lf 79791760533807327459983364) (lf 12885426216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055115281) (lf 1103463281693196296) (lf 26941055115281) (lf 26941055115281)) (node (lf 12691900403601361141784) (lf 909801897425715208) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195205)) (node (node (lf 12013707411) (lf 9371900847131911159852) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 137998776008726) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678076771388835266596) (lf 7305604288900155785236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539321)) (node (node (lf 172045) (lf 16643981402) (lf 172045) (lf 172045)) (node (lf 12027736546106405347334) (lf 134703328297008) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056437) (lf 8191246163922941165590) (lf 2056437) (lf 2056437)) (lf 12483354682)) (node (node (lf 11745419427) (lf 1117002666804461640) (lf 11745419427) (lf 11745419427)) (node (lf 1695943) (lf 5682263782215928414216) (lf 1695943) (lf 1695943)) (node (lf 3178761) (lf 7453376409769309945894) (lf 3178761) (lf 3178761)) (lf 1116976278524985368))))) (node (node (node (node (node (lf 155653) (lf 7822194189957278826520) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 9371972920119112007752) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101190349) (lf 7010429355525432049672) (lf 15101190349) (lf 15101190349)) (node (lf 3326217) (lf 93464394334250) (lf 3326217) (lf 3326217))) (node (node (lf 900799099506311300) (lf 15033172008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1130488177992351752) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 6051198665889813790732) (lf 50033349713947) (lf 50033349713947)) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 8634085127377715462188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866543) (lf 1130512368188047382) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369543845) (lf 828752501322055700) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 253975) (lf 136354475212896) (lf 253975) (lf 253975)) (node (lf 15503843527) (lf 16845045808) (lf 15503843527) (lf 15503843527)) (node (lf 2056403) (lf 738675007189975066) (lf 2056403) (lf 2056403)) (lf 12886040640))) (node (node (node (lf 1335431) (lf 7822257240352062128152) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 8412724216084984234060) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 828747002958528520) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231))) (node (node (lf 112711552835717) (lf 1026932871938015272) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819161239) (lf 137997836812296) (lf 12819161239) (lf 12819161239)) (node (lf 15101305045) (lf 7010456379322219577356) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 1252013892092182534) (lf 123157785346106) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 5033746499) (lf 134700509888538) (lf 5033746499) (lf 5033746499)) (node (lf 16711999689) (lf 765693306419363860) (lf 16711999689) (lf 16711999689)) (lf 10201653272)) (node (node (lf 253977) (lf 8633941019886220738618) (lf 253977) (lf 253977)) (node (lf 13490495625) (lf 134702925807678) (lf 13490495625) (lf 13490495625)) (node (lf 1693419988264583256) (lf 7305793443383040573466) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16643981319))) (node (node (node (lf 4630618117) (lf 918817892907712536) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 9371972926716181774420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 747672310840082440) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408169) (lf 891820484265033796) (lf 3408169) (lf 3408169))) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909034) (lf 134699570036748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 76971719917580) (lf 140202833862815) (lf 140202833862815)) (lf 3375461)) (node (node (lf 5972893717) (lf 112163608428616) (lf 5972893717) (lf 5972893717)) (node (lf 55530505183301) (lf 1130496976098770982) (lf 55530505183301) (lf 55530505183301)) (node (lf 137454725906634) (lf 7453367392674450538516) (lf 137454725906634) (lf 137454725906634)) (lf 94560953106443)) (node (node (lf 11208532131) (lf 8265042170506912530496) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576127045770) (lf 134703462678598) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056413) (lf 909817289648767012) (lf 2056413) (lf 2056413)) (lf 1144019866924613643))) (node (node (node (lf 188423) (lf 9150638986443679940632) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 9371999957110039068772) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 7231979435594699227144) (lf 53332287332425) (lf 53332287332425)) (lf 3359035)) (node (node (lf 3288473609) (lf 9150485875051465343020) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 1130493676355878932) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7231799298206673846292) (lf 15369789603) (lf 15369789603)) (lf 3342703)) (node (node (lf 6107127827) (lf 139651667968076) (lf 6107127827) (lf 6107127827)) (node (lf 125908377182341) (lf 1130507971483648042) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538181550126) (lf 828753600967917590) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 136348770959400)) (node (node (lf 94569074278532) (lf 7822338331533634011208) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832738445) (lf 6051162634893771505672) (lf 14832738445) (lf 14832738445)) (node (lf 140204511576254) (lf 91265371078694) (lf 140204511576254) (lf 140204511576254)) (lf 139646433181707)))) (node (node (node (node (lf 286731) (lf 102264782405656) (lf 286731) (lf 286731)) (node (lf 1333091880732508196) (lf 9372062992111659581512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1843407) (lf 666607517547266056) (lf 1843407) (lf 1843407)) (node (lf 3293453) (lf 7453376411968333201450) (lf 3293453) (lf 3293453))) (node (node (lf 106507) (lf 102260621656104) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 1130494775062216712) (lf 1466515) (lf 1466515)) (node (lf 104576584816600607743361050) (lf 828743704692031500) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3490121)) (node (node (lf 5704458261) (lf 9150611975841031946284) (lf 5704458261) (lf 5704458261)) (node (lf 9371810785588751483038) (lf 1130525562327777302) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012121219142) (lf 747678905225494548) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539325)) (node (node (lf 4228112411) (lf 136354743648356) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 16845226032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 747682207921127450) (lf 1728691) (lf 1728691)) (lf 14227767307))) (node (node (node (lf 1597579) (lf 8412580072309605793816) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 9150611993433217990732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 693629116787933192) (lf 14295916691) (lf 14295916691)) (node (lf 3522845) (lf 108863999901766) (lf 3522845) (lf 3522845))) (node (node (lf 918828891648401546) (lf 128649974726696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 104465954029718) (lf 1103463281961631756) (lf 104465954029718) (lf 104465954029718)) (node (lf 1826911) (lf 693631314334793740) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 10671562903) (lf 136351925076026) (lf 10671562903) (lf 10671562903)) (node (lf 13356277955) (lf 1103473179177041956) (lf 13356277955) (lf 13356277955)) (node (lf 2040009) (lf 891794094777827348) (lf 2040009) (lf 2040009)) (lf 900803497686532120)) (node (node (lf 532497) (lf 8412670162993851039802) (lf 532497) (lf 532497)) (node (lf 58829979623499) (lf 1103490773510832196) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712106168) (lf 84669778034714) (lf 16712106168) (lf 16712106168)) (lf 17046683659))) (node (node (node (lf 9463472261) (lf 8412670144302153367576) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 9371999948313946046548) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098995421161226388) (lf 7305676339897124077576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195179) (lf 107759522218052) (lf 3195179) (lf 3195179))) (node (node (lf 1302663) (lf 139649520484396) (lf 1302663) (lf 1302663)) (node (lf 105016045559963) (lf 1103489670241091596) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 7305766414088694906892) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 101715094462613) (lf 125357748158536) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681079912863791333380) (lf 138001058676774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742821) (lf 909808494495481876) (lf 7315742821) (lf 7315742821)) (lf 102263641554984)) (node (node (lf 11476983971) (lf 9150503900445091135552) (lf 11476983971) (lf 11476983971)) (node (lf 59928551661581) (lf 138001997742150) (lf 59928551661581) (lf 59928551661581)) (node (lf 1810621) (lf 891813892295540772) (lf 1810621) (lf 1810621)) (lf 1008916277022687304))) (node (node (node (lf 1237127) (lf 954857684640038952) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 137999716098084) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 882780299661443080) (lf 48933972287513) (lf 48933972287513)) (lf 3277119)) (node (node (lf 1187977) (lf 8412634126500250615852) (lf 1187977) (lf 1187977)) (node (lf 96114251527134608856825886) (lf 1130512368053829652) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772442819) (lf 6051225691885624573972) (lf 15772442819) (lf 15772442819)) (lf 3252619)) (node (node (lf 86871821664394) (lf 126458065109076) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670170696942895236) (lf 134701583630378) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 82469278056470) (lf 974899) (lf 974899)) (lf 900814488306286603)) (node (node (lf 1026915284114751620) (lf 9371864833728054919240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 828739306377019400) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619)) (lf 1144039658134208523)))) (node (node (node (node (lf 548899) (lf 116558433779736) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 8486457149184428113996) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843405) (lf 6124994647185017716744) (lf 1843405) (lf 1843405)) (node (lf 3260687) (lf 108863999754288) (lf 3260687) (lf 3260687))) (node (node (lf 1155211) (lf 105559156588584) (lf 1155211) (lf 1155211)) (node (lf 12416606375) (lf 134702523547656) (lf 12416606375) (lf 12416606375)) (node (lf 6241869901) (lf 7453151215494289850380) (lf 6241869901) (lf 6241869901)) (lf 3391821)) (node (node (lf 954846693886673028) (lf 9150638997438796218412) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691421881) (lf 1130496975293464602) (lf 106115691421881) (lf 106115691421881)) (node (lf 15503777959) (lf 7453232284685629177876) (lf 15503777959) (lf 15503777959)) (lf 3441023)) (node (node (lf 6375858207) (lf 139653412798566) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188648968) (lf 138001998348358) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 958549) (lf 891797393312710682) (lf 958549) (lf 958549)) (lf 1138778))) (node (node (node (lf 7158066364012550996100) (lf 7527172385566955733016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 9372062994310682837068) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 7231862342004387381256) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195173) (lf 12348932184) (lf 3195173) (lf 3195173))) (node (node (lf 385055) (lf 1144042956669141032) (lf 385055) (lf 385055)) (node (lf 16711622809) (lf 1103466580496564236) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 6272640659568023879692) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490139)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 137999715532836) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 855785094202769428) (lf 61030211084331) (lf 61030211084331)) (lf 83571944144920)) (node (node (lf 6510092313) (lf 1053944574500356154) (lf 6510092313) (lf 6510092313)) (node (lf 99740291233317385855918090) (lf 134703328460868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007707) (lf 7305658340891777351716) (lf 1007707) (lf 1007707)) (lf 1053944574500093959))) (node (node (node (lf 10000375941) (lf 1116976278525394968) (lf 10000375941) (lf 10000375941)) (node (lf 103365704237196) (lf 1117021358502264922) (lf 103365704237196) (lf 103365704237196)) (node (lf 14967005335) (lf 891787497708060680) (lf 14967005335) (lf 14967005335)) (node (lf 3326251) (lf 999907975236354118) (lf 3326251) (lf 3326251))) (node (node (lf 1695903) (lf 7527136367765052981292) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029098) (lf 1130514566540247052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101313244) (lf 891789697939456012) (lf 15101313244) (lf 15101313244)) (lf 3457383)) (node (node (lf 84122707067016) (lf 139651399532616) (lf 84122707067016) (lf 84122707067016)) (node (lf 125908377182403) (lf 1130512369261789222) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693613) (lf 7305604289999667413014) (lf 7315693613) (lf 7315693613)) (lf 116557292929064)) (node (node (lf 15235113123) (lf 1116998268757950528) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939107644646129676) (lf 138002266177610) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826975227967) (lf 7453376408669798318116) (lf 69826975227967) (lf 69826975227967)) (lf 1008918476045942860))) (node (node (node (lf 40134926016521) (lf 1035922479140667432) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226791) (lf 16845283438) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 891787498916200456) (lf 66526963769369) (lf 66526963769369)) (lf 3522881)) (node (node (lf 1812127763) (lf 8265096202707324796972) (lf 1812127763) (lf 1812127763)) (node (lf 12953575599) (lf 1130493676490096662) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426180) (lf 828747003763834900) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3449251)) (node (node (lf 221205) (lf 15033172058) (lf 221205) (lf 221205)) (node (lf 12027628456416746422278) (lf 16443179056) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811059) (lf 7305793441184017317910) (lf 811059) (lf 811059)) (lf 1116987274916986924)) (node (node (lf 88859811084653856798556166) (lf 9150539933640156676168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 630578720528236552) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 855775194571587622) (lf 3449251) (lf 3449251)) (lf 1144050654123114616)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1008918473160212556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101141137) (lf 7305586267904576503816) (lf 15101141137) (lf 15101141137)) (node (lf 3211543) (lf 909835981346619440) (lf 3211543) (lf 3211543))) (node (node (lf 1155085) (lf 1026930672914726952) (lf 1155085) (lf 1155085)) (node (lf 12416508055) (lf 1130512367248523272) (lf 12416508055) (lf 12416508055)) (node (lf 794717) (lf 7305586270103599759372) (lf 794717) (lf 794717)) (lf 3391829)) (node (node (lf 116558434312324) (lf 109963645616186) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953551032) (lf 1130511268944838682) (lf 12953551032) (lf 12953551032)) (node (lf 16711999717) (lf 828755799856988180) (lf 16711999717) (lf 16711999717)) (lf 9060024331)) (node (node (lf 12819095703) (lf 7527136375461634375738) (lf 12819095703) (lf 12819095703)) (node (lf 13490512009) (lf 16845832302) (lf 13490512009) (lf 13490512009)) (node (lf 8523817079) (lf 101165405241370) (lf 8523817079) (lf 8523817079)) (lf 15033524320))) (node (node (node (lf 2483101701) (lf 8633977029991542095896) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 8412724220483030745172) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400632900) (lf 747672308155727880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227943) (lf 891817185730150462) (lf 3227943) (lf 3227943))) (node (node (lf 1187979) (lf 112161729380396) (lf 1187979) (lf 1187979)) (node (lf 34638576115755) (lf 1103473177566429196) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321423) (lf 7305676342096147333132) (lf 15101321423) (lf 15101321423)) (lf 3408225)) (node (node (lf 1677910025) (lf 126456722931776) (lf 1677910025) (lf 1677910025)) (node (lf 15235375299) (lf 134701180977188) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609002) (lf 7305766418486741418004) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1035911486239457304)) (node (node (lf 2885984291) (lf 9371999934020294885434) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 134703328641092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056379) (lf 765702102512386084) (lf 2056379) (lf 2056379)) (lf 1144016568389681163))) (node (node (node (lf 13221666949) (lf 8634085116382599184408) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 9371981940512506298464) (lf 3288719403) (lf 3288719403)) (node (lf 14899888278) (lf 882806691161735176) (lf 14899888278) (lf 14899888278)) (node (lf 3178801) (lf 111058057101386) (lf 3178801) (lf 3178801))) (node (node (lf 1140957193) (lf 9371810775139363586092) (lf 1140957193) (lf 1140957193)) (node (lf 12953559227) (lf 137998105427980) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 6124994653782087483412) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 101165338624136) (lf 125358016593996) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111478853765) (lf 1130525563401519142) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324303) (lf 738672805482364950) (lf 69826438324303) (lf 69826438324303)) (lf 128651921014824)) (node (node (lf 88255274378863047984037892) (lf 9150593972437638709312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980237) (lf 138003608354910) (lf 13758980237) (lf 13758980237)) (node (lf 14093884496544902398014) (lf 90167336173604) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1144030862041055243))) (node (node (node (lf 79791760605864921497911300) (lf 13422362664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 1130484879457419272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900407449987383320) (lf 999873890375893000) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227973)) (node (node (lf 14161191059) (lf 1008900880974168108) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117023) (lf 138001058545686) (lf 140200686117023) (lf 140200686117023)) (node (lf 13134604257418382180388) (lf 7453178241490100633620) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3187075)) (node (node (lf 761869) (lf 17046683738) (lf 761869) (lf 761869)) (node (lf 12027736546106338197510) (lf 134703462531120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007267) (lf 6125057707475405668378) (lf 2007267) (lf 2007267)) (lf 12482723851)) (node (node (lf 127005338427555) (lf 1144024264971337800) (lf 127005338427555) (lf 127005338427555)) (node (lf 1827023) (lf 6124985639985762959368) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 891803991590617126) (lf 3211529) (lf 3211529)) (lf 1143997876691861528))))) (node (node (node (node (node (lf 286725) (lf 8264916047727113371672) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 9371981927318366765128) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695949) (lf 7231790284410349322248) (lf 1695949) (lf 1695949)) (node (lf 3178765) (lf 891813892698193962) (lf 3178765) (lf 3178765))) (node (node (lf 900803497552822404) (lf 15704342568) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959840803) (lf 1103472077786349576) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357961290) (lf 6124985642184786214924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293511)) (node (node (lf 1220629) (lf 9150593961442522431532) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 1130514567211335702) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099004218327990436) (lf 7231862348601457147924) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441021)) (node (node (lf 516127) (lf 139653010145376) (lf 516127) (lf 516127)) (node (lf 8486430125394151096454) (lf 134705073340464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056371) (lf 828753601236353050) (lf 2056371) (lf 2056371)) (lf 13422878792))) (node (node (node (lf 1597575) (lf 837753099614896152) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 8634085144969901506636) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 7010456377123196321800) (lf 6107603027) (lf 6107603027)) (node (lf 3195163) (lf 107764488273988) (lf 3195163) (lf 3195163))) (node (node (lf 774698310208405636) (lf 1117004865827602472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 104465954128038) (lf 1130525561388253192) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101305037) (lf 7231817308207136849932) (lf 15101305037) (lf 15101305037)) (lf 3178841)) (node (node (lf 1252017190694215686) (lf 125356808634426) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 5570617411) (lf 137999044771866) (lf 5570617411) (lf 5570617411)) (node (lf 2040037) (lf 101165002260500) (lf 2040037) (lf 2040037)) (lf 10201686040)) (node (node (lf 532511) (lf 9371810782835944980538) (lf 532511) (lf 532511)) (node (lf 1646729) (lf 138001460691006) (lf 1646729) (lf 1646729)) (node (lf 206716307161204) (lf 7453376403172240179226) (lf 206716307161204) (lf 206716307161204)) (lf 16644104312))) (node (node (node (lf 2483200005) (lf 9150503878454858579992) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 9150621005030519259220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510330671253) (lf 747672312316477448) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457321) (lf 8191246189211708604484) (lf 3457321) (lf 3457321))) (node (node (lf 1302667) (lf 126455380754476) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909018) (lf 137998104920076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587343) (lf 882806691430170636) (lf 17114587343) (lf 17114587343)) (lf 3391845)) (node (node (lf 48929945329673) (lf 116561655005256) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 134701314867238) (lf 55531042054213) (lf 55531042054213)) (node (lf 137454725906602) (lf 882786896731209748) (lf 137454725906602) (lf 137454725906602)) (lf 94567328481320)) (node (node (lf 11476967587) (lf 9150485886046581620800) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1103503967784779846) (lf 1679437) (lf 1679437)) (node (lf 2056381) (lf 90165859450916) (lf 2056381) (lf 2056381)) (lf 954873081225707592))) (node (node (node (lf 319495) (lf 9371999915328597213208) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 9372063007504822370404) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 7305766411889671651336) (lf 66526963769429) (lf 66526963769429)) (lf 3391803)) (node (node (lf 401425) (lf 9371846803936382615596) (lf 401425) (lf 401425)) (node (lf 35738356244511) (lf 134702523645972) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 7453160227091591118868) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 6107389979) (lf 14227816532) (lf 6107389979) (lf 6107389979)) (node (lf 8412670172896167502018) (lf 1130511270018580522) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007735) (lf 747680007421476886) (lf 1007735) (lf 1007735)) (lf 139646432772107)) (node (node (lf 125355869642914) (lf 918844281186779208) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793800333) (lf 6124949611188743929864) (lf 121509793800333) (lf 121509793800333)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075)) (lf 1026943867054456843)))) (node (node (node (node (lf 548875) (lf 105563317338136) (lf 548875) (lf 548875)) (node (lf 1333088032240467976) (lf 954875277229064268) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15101173961) (lf 666607519023661064) (lf 15101173961) (lf 15101173961)) (node (lf 3162383) (lf 891806190613872682) (lf 3162383) (lf 3162383))) (node (node (lf 221195) (lf 1035930175722176552) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 1130496974085505032) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 7010429357724455305228) (lf 1810525) (lf 1810525)) (lf 3195211)) (node (node (lf 117108257235091) (lf 9371972904725949218860) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581121) (lf 137998776516630) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 828753600833699860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359103)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 138001461477438) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126034062429536434) (lf 7305676349792728727578) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 14228217940))) (node (node (node (lf 1335443) (lf 8633941001194523066392) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 9371972922318135263308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 6272631650169745866760) (lf 1728707) (lf 1728707)) (node (lf 3178785) (lf 999907981276201030) (lf 3178785) (lf 3178785))) (node (node (lf 918828891447050372) (lf 136347495645224) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465551376534) (lf 1130484879725854732) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825498701915) (lf 828752500785184780) (lf 69825498701915) (lf 69825498701915)) (lf 3391835)) (node (node (lf 1253527) (lf 139650460008506) (lf 1253527) (lf 1253527)) (node (lf 13624713411) (lf 1130494776941264932) (lf 13624713411) (lf 13624713411)) (node (lf 136354878750920) (lf 909808493555744788) (lf 136354878750920) (lf 136354878750920)) (lf 918817895927611416)) (node (node (lf 794641) (lf 1008908577555562554) (lf 794641) (lf 794641)) (node (lf 58829979639883) (lf 1130512371275055172) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056315) (lf 747687701318516772) (lf 2056315) (lf 2056315)) (lf 954865384644313146))) (node (node (node (lf 10000343173) (lf 8634031073187070640152) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 9372062998708729348180) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 765686709349597192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244331) (lf 909835982286176326) (lf 3244331) (lf 3244331))) (node (node (lf 1433735) (lf 7084387488397454164012) (lf 1433735) (lf 1433735)) (node (lf 103916399583387) (lf 1130511268005314572) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338137) (lf 855760900920426508) (lf 6510338137) (lf 6510338137)) (lf 3539301)) (node (node (lf 101715094462601) (lf 126457259802696) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111478853827) (lf 1130507971215212582) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315742797) (lf 909808495971876884) (lf 7315742797) (lf 7315742797)) (lf 105562176487464)) (node (node (lf 12013854883) (lf 8265096213702441074752) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601153092) (lf 134703731114058) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 137455329837244) (lf 101166076510244) (lf 137455329837244) (lf 137455329837244)) (lf 1144024264971190283))) (node (node (node (lf 1368199) (lf 94564040146984) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 138001460928574) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 8191237149027105013768) (lf 66526426865689) (lf 66526426865689)) (lf 3309887)) (node (node (lf 1204243) (lf 8633995055385167888428) (lf 1204243) (lf 1204243)) (node (lf 11732696719070832476190) (lf 134700107235348) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442787) (lf 6125012668180596998164) (lf 15772442787) (lf 15772442787)) (lf 3375481)) (node (node (lf 102265185853578) (lf 128657088397396) (lf 102265185853578) (lf 102265185853578)) (node (lf 8412670172896167501956) (lf 138000118513706) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1007715) (lf 882806692101259286) (lf 1007715) (lf 1007715)) (lf 954857684640038923)) (node (node (lf 125355869642884) (lf 954873078205808712) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 7231754255613330292744) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 101166210547750) (lf 3260675) (lf 3260675)) (lf 1117019160485757030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201284632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 8634031101774372962380) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101173905) (lf 675614714117668872) (lf 15101173905) (lf 15101173905)) (node (lf 3293455) (lf 12348932144) (lf 3293455) (lf 3293455))) (node (node (lf 1269899) (lf 918844280247222312) (lf 1269899) (lf 1269899)) (node (lf 12416606359) (lf 138001058430984) (lf 12416606359) (lf 12416606359)) (node (lf 761947) (lf 666609716570521612) (lf 761947) (lf 761947)) (lf 3457357)) (node (node (lf 116558434312338) (lf 9371999926323713490988) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115624304824) (lf 137999044444186) (lf 106115624304824) (lf 106115624304824)) (node (lf 127008828350631) (lf 747678907909849108) (lf 127008828350631) (lf 127008828350631)) (lf 3506559)) (node (node (lf 10671579287) (lf 136355146301546) (lf 10671579287) (lf 10671579287)) (node (lf 13490512069) (lf 16443179096) (lf 13490512069) (lf 13490512069)) (node (lf 2040053) (lf 84668301312026) (lf 2040053) (lf 2040053)) (lf 15033171975))) (node (node (node (lf 1089541) (lf 7822320290746845429784) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1008922871206723668) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 7305649318299359805448) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 7305793463174249873470) (lf 3227941) (lf 3227941))) (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (node (lf 136902151184537) (lf 1130488178260787212) (lf 136902151184537) (lf 136902151184537)) (node (lf 105785658228184424664121374) (lf 828753600296828940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539291)) (node (node (lf 1677910037) (lf 12885639232) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 134702523777060) (lf 14161600707) (lf 14161600707)) (node (lf 59930564976683) (lf 882806691967041556) (lf 59930564976683) (lf 59930564976683)) (lf 1008889888475185176)) (node (node (lf 10625756967207314849808) (lf 1144016568389943354) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 99740291233317385788735498) (lf 138001863344196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007675) (lf 7453232293481722200100) (lf 1007675) (lf 1007675)) (lf 1053944576715079738))) (node (node (node (lf 11074117765) (lf 1143997876692271128) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1144042956669141082) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14161600663) (lf 74772696662024) (lf 14161600663) (lf 14161600663)) (node (lf 3391789) (lf 108859033845830) (lf 3391789) (lf 3391789))) (node (node (lf 1695919) (lf 7822284272944942678060) (lf 1695919) (lf 1695919)) (node (lf 9224227824150620029082) (lf 134699570364428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 909804096448970764) (lf 1859683) (lf 1859683)) (lf 3359083)) (node (node (lf 101165338640532) (lf 116561923440716) (lf 101165338640532) (lf 101165338640532)) (node (lf 117111747322053) (lf 1130514568285077542) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315497005) (lf 693636811892932630) (lf 7315497005) (lf 7315497005)) (lf 123154362794024)) (node (node (lf 8338730055520019054755) (lf 1144019866924826688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285601103884) (lf 134705073340504) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438225983) (lf 891802892078989348) (lf 69826438225983) (lf 69826438225983)) (lf 1008922873824018516))) (node (node (node (lf 40134926082057) (lf 1053936877918584872) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465350082726) (lf 1103458883646619656) (lf 104465350082726) (lf 104465350082726)) (node (lf 66526426767385) (lf 8191246156226359771144) (lf 66526426767385) (lf 66526426767385)) (lf 3547567)) (node (node (lf 10134659219) (lf 8634031084182186917932) (lf 10134659219) (lf 10134659219)) (node (lf 12953575583) (lf 1130494776001740822) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426148) (lf 7010456383720266088468) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473785)) (node (node (lf 221197) (lf 15301640282) (lf 221197) (lf 221197)) (node (lf 98531217785703672605851654) (lf 16845832240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 882787996242837526) (lf 679987) (lf 679987)) (lf 1144008871808172043)) (node (node (lf 10847144907794660253702) (lf 9371900862525073948744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449862223) (lf 630578722004631560) (lf 7449862223) (lf 7449862223)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795)) (lf 10200875032)))) (node (node (node (node (lf 1335429) (lf 128653061865496) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1053954470105006156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646737) (lf 675614716802023432) (lf 1646737) (lf 1646737)) (node (lf 3227927) (lf 108857557303344) (lf 3227927) (lf 3227927))) (node (node (lf 5167751181) (lf 1053952271081603112) (lf 5167751181) (lf 5167751181)) (node (lf 12819259559) (lf 1103492968507588616) (lf 12819259559) (lf 12819259559)) (node (lf 6241820749) (lf 675616915825278988) (lf 6241820749) (lf 6241820749)) (lf 3424597)) (node (node (lf 1237015) (lf 112162668904506) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1130512368456482842) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 7231889370199221420052) (lf 15504023753) (lf 15504023753)) (lf 83571943735320)) (node (node (lf 14966579351) (lf 864793389076840506) (lf 14966579351) (lf 14966579351)) (node (lf 13490512009) (lf 1130511271360757822) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 7231979445490303877146) (lf 8121147495) (lf 8121147495)) (lf 15301640203))) (node (node (node (lf 4630585349) (lf 9150485864056349065240) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9150593983432754987092) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 828753600028393480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260711) (lf 8191246185913173721150) (lf 3260711) (lf 3260711))) (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (node (lf 34638576115739) (lf 1130494775330652172) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114603743) (lf 7453250294686092181516) (lf 17114603743) (lf 17114603743)) (lf 3440993)) (node (node (lf 5972893719) (lf 128655746220096) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 1103503965503078436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261412394) (lf 7453340371076686266388) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1116976279532273688)) (node (node (lf 2886000675) (lf 9372062984415078187066) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 138001863524420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007725) (lf 101166076002340) (lf 1007725) (lf 1007725)) (lf 1144016569262653498))) (node (node (node (lf 13221798021) (lf 9150593950447406153752) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 9372063005305799114848) (lf 3288719399) (lf 3288719399)) (node (lf 14094483606) (lf 891813890416492552) (lf 14094483606) (lf 14094483606)) (lf 3211569)) (node (node (lf 139277) (lf 7527172396562072010796) (lf 139277) (lf 139277)) (node (lf 12685107373) (lf 1130485979774369812) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 6272568606372032331796) (lf 15504023779) (lf 15504023779)) (lf 3162479)) (node (node (lf 1269787) (lf 126457528238156) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 137999850258470) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438291535) (lf 7231862349700968775702) (lf 69826438291535) (lf 69826438291535)) (lf 128652189450280)) (node (node (lf 10773348923200854310916) (lf 9371954901322555981888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793849485) (lf 5460866824533992112136) (lf 121509793849485) (lf 121509793849485)) (node (lf 14093884496544365527102) (lf 828755801064947750) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1144030862913814612))) (node (node (node (lf 79791760605869320014209030) (lf 13690830888) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215841098488869093392) (lf 1103464381204840456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398212635) (lf 74774173384712) (lf 51133398212635) (lf 51133398212635)) (lf 3342661)) (node (node (lf 10403111059) (lf 1035922479141044268) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 1130507970141470742) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 693635712381304852) (lf 15369789637) (lf 15369789637)) (lf 3219847)) (node (node (lf 1279072873453092876) (lf 125359358771296) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13490512067) (lf 138001997414448) (lf 13490512067) (lf 13490512067)) (node (lf 2007251) (lf 738675004505620506) (lf 2007251) (lf 2007251)) (lf 12483387450)) (node (node (lf 15503515811) (lf 9150593976835685220424) (lf 15503515811) (lf 15503515811)) (node (lf 13893198023) (lf 6272559592575707807752) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 8191246172719034187814) (lf 3227913) (lf 3227913)) (lf 94568200896536))))) (node (node (node (node (node (lf 548869) (lf 9150359763266782461976) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 9150639012831959007304) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101190345) (lf 7305577260705321746440) (lf 15101190345) (lf 15101190345)) (node (lf 3195149) (lf 7305793452179133595690) (lf 3195149) (lf 3195149))) (node (node (lf 900803498022609030) (lf 16643981352) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1532083) (lf 1130493675550572552) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 6272559594774731063308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342663)) (node (node (lf 1677893651) (lf 9371954890327439704108) (lf 1677893651) (lf 1677893651)) (node (lf 17114325167) (lf 134700241453078) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 738671708655091732) (lf 1892455) (lf 1892455)) (lf 3473789)) (node (node (lf 778271) (lf 126459138850916) (lf 778271) (lf 778271)) (node (lf 1646665) (lf 138003608223792) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 7305658335394219212826) (lf 1859795) (lf 1859795)) (lf 13690830859))) (node (node (node (lf 1204363) (lf 8633913979596758794264) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 9150593979034708475980) (lf 129205167038635) (lf 129205167038635)) (node (lf 1745107) (lf 7305604282303086018568) (lf 1745107) (lf 1745107)) (node (lf 3375389) (lf 107764488454212) (lf 3375389) (lf 3375389))) (node (node (lf 918813498284261508) (lf 1026937269984591912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104465954128022) (lf 134699302109192) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832804045) (lf 7305604284502109274124) (lf 14832804045) (lf 14832804045)) (lf 3277145)) (node (node (lf 1252017190627065862) (lf 126456320278586) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 5570650179) (lf 1130525562596212762) (lf 5570650179) (lf 5570650179)) (node (lf 1876169) (lf 855765297221992468) (lf 1876169) (lf 1876169)) (lf 837753102634795032)) (node (node (lf 532505) (lf 8412634134196832010298) (lf 532505) (lf 532505)) (node (lf 1663051) (lf 1130525565012131902) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583256) (lf 891797394520850458) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16643981323))) (node (node (node (lf 4630683653) (lf 954846689926742040) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 9371981933915436531796) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098999269653364932) (lf 765686706665242632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3522857) (lf 891820485741428804) (lf 3522857) (lf 3522857))) (node (node (lf 1433739) (lf 128654404042796) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957843482) (lf 134702523580428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587295) (lf 891813890684928012) (lf 17114587295) (lf 17114587295)) (lf 3424613)) (node (node (lf 5972893705) (lf 13422510152) (lf 5972893705) (lf 5972893705)) (node (lf 55531042086981) (lf 137999849750566) (lf 55531042086981) (lf 55531042086981)) (node (lf 137454725709994) (lf 882786898207604756) (lf 137454725709994) (lf 137454725709994)) (lf 1105960)) (node (node (lf 12013838499) (lf 8265060184905422045248) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 1130525565549002822) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007261) (lf 90167335845924) (lf 2007261) (lf 2007261)) (lf 109960491647048))) (node (node (node (lf 581639) (lf 11543085096) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 9372063010803357253738) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 855758701897170952) (lf 53332287332377) (lf 53332287332377)) (lf 3506491)) (node (node (lf 9731940489) (lf 7822338316140471222316) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 138001058529300) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 675621313871790100) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 50031738740763) (lf 123159530176596) (lf 50031738740763) (lf 50031738740763)) (node (lf 7822338331541218279556) (lf 1130512369530224682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974947) (lf 101165136478230) (lf 974947) (lf 974947)) (lf 11543085067)) (node (node (lf 1026915284114751620) (lf 8633995070778330677320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 6272523563778688778248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195139) (lf 882806693175001126) (lf 3195139) (lf 3195139)) (lf 1117015861950873696)))) (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (node (lf 1333091880732491784) (lf 8265096220299510841420) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1679561) (lf 5682272789415183171592) (lf 1679561) (lf 1679561)) (node (lf 3211535) (lf 891806192090267690) (lf 3211535) (lf 3211535))) (node (node (lf 352267) (lf 1053944574500093992) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 134699301601288) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 7231790286609372577804) (lf 6510321755) (lf 6510321755)) (lf 3293515)) (node (node (lf 117108257235077) (lf 9150620983040286703660) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592305) (lf 1130493676758532122) (lf 4362592305) (lf 4362592305)) (node (lf 15504007367) (lf 7231871355800711905300) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 4228112407) (lf 128658296356966) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 134703329247300) (lf 48933166948361) (lf 48933166948361)) (node (lf 991349) (lf 765696604954247194) (lf 991349) (lf 991349)) (lf 1106010))) (node (node (node (lf 1597587) (lf 9150449835259330035736) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 9371981929517390020684) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728659) (lf 738665108900970504) (lf 1728659) (lf 1728659)) (node (lf 3244321) (lf 108864000081990) (lf 3244321) (lf 3244321))) (node (node (lf 253969) (lf 139646433181736) (lf 253969) (lf 253969)) (node (lf 12953526425) (lf 1103464381473275916) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451407) (lf 7231862344203410636812) (lf 69825364451407) (lf 69825364451407)) (lf 3440987)) (node (node (lf 1237139) (lf 109964048269376) (lf 1237139) (lf 1237139)) (node (lf 14161584323) (lf 1130496975964553252) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 81369766428692) (lf 1925227) (lf 1925227)) (lf 954846692946640920)) (node (node (lf 794689) (lf 1026922976333479994) (lf 794689) (lf 794689)) (node (lf 58829979607107) (lf 1103492972534120516) (lf 58829979607107) (lf 58829979607107)) (node (lf 1040507) (lf 828753601907441700) (lf 1040507) (lf 1040507)) (lf 102260621656075))) (node (node (node (lf 11074084997) (lf 9150539907251877609496) (lf 11074084997) (lf 11074084997)) (node (lf 103365704237220) (lf 1053968763756265562) (lf 103365704237220) (lf 103365704237220)) (node (lf 1098999269653250196) (lf 101164196954120) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260715) (lf 8191264204709729747014) (lf 3260715) (lf 3260715))) (node (node (lf 1695879) (lf 8633913990591875072044) (lf 1695879) (lf 1695879)) (node (lf 105015911276715) (lf 1103490769752735756) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348696) (lf 7305793435686459179020) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359079)) (node (node (lf 101715094446217) (lf 128656283091016) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 1130511269750145062) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315742765) (lf 81371243151380) (lf 7315742765) (lf 7315742765)) (lf 109960223064104)) (node (node (lf 15235080355) (lf 8412670166292385923136) (lf 15235080355) (lf 15235080355)) (node (lf 12249052438445024641036) (lf 138002265997386) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2089087) (lf 7305793448880598712356) (lf 2089087) (lf 2089087)) (lf 1144024265844047944))) (node (node (node (lf 1630343) (lf 1008900880973791272) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 138002266234954) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 882780301137838088) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 1543675923) (lf 9150503889449974857772) (lf 1543675923) (lf 1543675923)) (node (lf 12953575611) (lf 137998642298900) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 6272586620770541846548) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408249)) (node (node (lf 102264984453258) (lf 136353669906516) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1130525563669954602) (lf 1630279) (lf 1630279)) (node (lf 1007699) (lf 891813891356016662) (lf 1007699) (lf 1007699)) (lf 1008900880973791243)) (node (node (lf 1368103) (lf 8265096218100487585864) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 7305541231908302716936) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163)) (lf 1117019160754192486)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (node (lf 58827831861283) (lf 9150539935839179931724) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679505) (lf 828744803935240200) (lf 1679505) (lf 1679505)) (node (lf 3326223) (lf 891820483057057840) (lf 3326223) (lf 3326223))) (node (node (lf 1400971) (lf 954873077803057192) (lf 1400971) (lf 1400971)) (node (lf 12819308711) (lf 1130507969201946632) (lf 12819308711) (lf 12819308711)) (node (lf 6510321749) (lf 8191020978444014092300) (lf 6510321749) (lf 6510321749)) (lf 3490125)) (node (node (lf 954846693886673028) (lf 9372062976718496792620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953567420) (lf 138001058578458) (lf 12953567420) (lf 12953567420)) (node (lf 127008761233574) (lf 747678909386244116) (lf 127008761233574) (lf 127008761233574)) (lf 3539327)) (node (node (lf 12819095707) (lf 139653681234026) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 138003608961118) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 84669777707034) (lf 2007269) (lf 2007269)) (lf 15033491552))) (node (node (node (lf 872488965) (lf 900803494398197784) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1117009263874228308) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 738665111585325064) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162407) (lf 882809986475393086) (lf 3162407) (lf 3162407))) (node (node (lf 647215) (lf 105564659515436) (lf 647215) (lf 647215)) (node (lf 136352328261784) (lf 1103472078054785036) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357932668928030) (lf 7305658327697637818380) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277151)) (node (node (lf 13745439023113) (lf 123158187999296) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 138001058660388) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 909828289731313684) (lf 61030076604459) (lf 61030076604459)) (lf 1008889888743620632)) (node (node (lf 1335331) (lf 8634103149472806371386) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 1103503967650562116) (lf 129206509478091) (lf 129206509478091)) (node (lf 2089211) (lf 747687704002871332) (lf 2089211) (lf 2089211)) (lf 1116994971229945914))) (node (node (node (lf 13221601413) (lf 8412724187497681911832) (lf 13221601413) (lf 13221601413)) (node (lf 103365704188044) (lf 1144050653250650202) (lf 103365704188044) (lf 103365704188044)) (node (lf 14966907031) (lf 74774173057032) (lf 14966907031) (lf 14966907031)) (node (lf 3457325) (lf 999907976310145094) (lf 3457325) (lf 3457325))) (node (node (lf 7600842271574581133446) (lf 8265006130714777223212) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9224218816401005428890) (lf 1103503963892465676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6913040483) (lf 76973196640268) (lf 6913040483) (lf 6913040483)) (lf 3391851)) (node (node (lf 828746454143238280) (lf 13690945612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840344261) (lf 134701315194918) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324327) (lf 693636813369327638) (lf 69826438324327) (lf 69826438324327)) (lf 126452897726504)) (node (node (lf 1351717) (lf 8412724209487914467392) (lf 1351717) (lf 1351717)) (node (lf 13758980293) (lf 16442572888) (lf 13758980293) (lf 13758980293)) (node (lf 14093884496544902529118) (lf 8191246171619522560036) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1026937269984591883))) (node (node (node (lf 79790579942186610048679940) (lf 1144008871808172072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 1130480481410842632) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691792317210304249880) (lf 891787500392595464) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178821)) (node (node (lf 10403094675) (lf 9150539918246993887276) (lf 10403094675) (lf 10403094675)) (node (lf 17114341567) (lf 1130496975025029142) (lf 17114341567) (lf 17114341567)) (node (lf 13134604253569890156580) (lf 7231817312605183361044) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506553)) (node (node (lf 761883) (lf 15704342618) (lf 761883) (lf 761883)) (node (lf 12027736542807803314182) (lf 138001460478000) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 111830139851395718072385586) (lf 891795195497594902) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144008872681259052)) (node (node (lf 10847144907794593103878) (lf 1008916274136957000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695947) (lf 5534689829625983565832) (lf 1695947) (lf 1695947)) (node (lf 3383707) (lf 882796792335859750) (lf 3383707) (lf 3383707)) (lf 1053925882802274328)))) (node (node (node (node (lf 1597573) (lf 136349643374616) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1117004865827717196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843345) (lf 675614718278418440) (lf 1843345) (lf 1843345)) (node (lf 3277079) (lf 999907975236206640) (lf 3277079) (lf 3277079))) (node (node (lf 81000834017446539126980612) (lf 1117002666804314152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819259543) (lf 1130514566271811592) (lf 12819259543) (lf 12819259543)) (node (lf 761941) (lf 6051225687487578062860) (lf 761941) (lf 761941)) (lf 3473749)) (node (node (lf 10256524826167014998022) (lf 116560715481146) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4765294659) (lf 1130514567479771162) (lf 4765294659) (lf 4765294659)) (node (lf 2040039) (lf 7305676346494193844244) (lf 2040039) (lf 2040039)) (lf 83565568262155)) (node (node (lf 14966841503) (lf 8265006138411358617658) (lf 14966841503) (lf 14966841503)) (node (lf 1646789) (lf 1130512370872401982) (lf 1646789) (lf 1646789)) (node (lf 8523800679) (lf 7305766421785276301338) (lf 8523800679) (lf 8523800679)) (lf 15436144742))) (node (node (node (lf 1409392645) (lf 9371846792941266337816) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 9371954912317672259668) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 7231871349203642138632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3309863) (lf 891817187206545470) (lf 3309863) (lf 3309863))) (node (node (lf 1302673) (lf 11543461932) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 1130496974353940492) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 765688908372852748) (lf 15101321375) (lf 15101321375)) (lf 3490145)) (node (node (lf 48929945346057) (lf 136352327729216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 1130525563267301412) (lf 1613893) (lf 1613893)) (node (lf 109412288167125515646877738) (lf 855765298966937620) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 94560953106439)) (node (node (lf 3422904355) (lf 7822320312737077985344) (lf 3422904355) (lf 3422904355)) (node (lf 1053955576194228362) (lf 1103492972668338246) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 893021) (lf 882795691481890852) (lf 893021) (lf 893021)) (lf 1116998269764829248))) (node (node (node (lf 1105927) (lf 9371954879332323426328) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 9371981942711529554020) (lf 4228259887) (lf 4228259887)) (node (lf 14899789974) (lf 101164197281800) (lf 14899789974) (lf 14899789974)) (lf 3244337)) (node (node (lf 3288473613) (lf 7822320301741961707564) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 1130488178797658132) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 828744804740546580) (lf 15772459235) (lf 15772459235)) (lf 3285391)) (node (node (lf 3959676955) (lf 128656551526476) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 138000118186026) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291503) (lf 738672808166719510) (lf 69826438291503) (lf 69826438291503)) (lf 136348502523944)) (node (node (lf 125905692565667) (lf 9150639008433912496192) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738501) (lf 5534653800828964536328) (lf 14832738501) (lf 14832738501)) (node (lf 17114808542) (lf 101166210220070) (lf 17114808542) (lf 17114808542)) (lf 123154631229530))) (node (node (node (lf 684626317392527492) (lf 14227767336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 1130485978969063432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905995) (lf 5534689831825006821388) (lf 52232909905995) (lf 52232909905995)) (lf 3162439)) (node (node (lf 12013756563) (lf 1144008871808548908) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 1103489670912180246) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 8191048004439824875540) (lf 15369789605) (lf 15369789605)) (lf 3375485)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 138002265882672) (lf 15503794375) (lf 15503794375)) (node (lf 2007219) (lf 828752501724708890) (lf 2007219) (lf 2007219)) (lf 12886007872)) (node (node (lf 15503581351) (lf 9371954905720602493000) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 666607514862911496) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 891803993067012134) (lf 3260681) (lf 3260681)) (lf 7084324427007554584600))))))
set_option maxRecDepth 524288 in
private def p28337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c543805300fd3c760498173014a014c5714f1582da09cc04989171e26099c04781970336067c0bf80bf0b8a093c2dc8f15162a2be45c383f51e362a4402580a907b62dfc29b848111553be60318ef89e37018c01d80e102763c6603b8ed981723b642fc4f1582da09cc04989171e26066c0cf817f046e0a5c0728267011e3c5432d85e50c1a3c5e57d8b9700c60fd405c4f1584ce09f2789c29716c13c4600e8f0b8b8a09cc0498917049e0a5c36880a49e072cdc448cb7504122a52368c5c50b7616dc05f86d0911b16ec2db82131122155c44649178b7616e4785416d8b8a16ec2dc816d1e06024c48b8b9b04e6093c785c1cb04653bfe1ca83689737245c5a08f031dfe160c5ae8f0b040a2aa45cd8069009601fc041839d1e1f053422e4f0b922e2d045ae81b900ca05b411a85c50b7616dc78580af016605fc5c5824f04e20c2c786c30d1e113a9e753827a9e172e2c48b8b4116ba06e4781809302da17142dd85b9049e09c4119802d1de22ca40468f0b01ca3b5a785c5bb04e216e478180930466008c77f83e91d92035c0cf8bda9daf09740328ecd81723b2e30885eb0c7607c248bcf031dfe05b4124805516e22e2c047825b122e032c0bf819f0336065c5ed8b0d16523b2403180e5017218442f5863b1d9a2d747708207155201fc0998ed6922f17142dd85b7122e09cc18582970635245e48b8aa91d962d72285c50b0c6d245e7818ee91652015477f8b9b00d201fc0a789169dd7062408f4ecb9e0605b45c5820704922dc40de825b1dd63b2a784c27b1d4e07c2783c6fb0c6d3c16034807e9e0705b4780c5c50b7616e41298257012e09c477e4eff82da17142dd85b901760304074825304ae3bf60e282329df71bec33f4ee58dfa183a0b6c16d17353b5e07980631de923e62e285bb0b6e23e276aced90c59085676a817501262b6a0b6cb8b10d22dc410a8237168208e456d80550126096c2dd8ee51de62aa405280bf02da0a6414b8b29161a2d7407981bd1dad3be60798ef781723bd630885eb0c3a0482779c0550126039c0524ef1832e1dda775c06503e218dc2f285f901c63b9476b813b000601da76bc0650276081c08f81f11da3187c36f863c90ef047c03b886d8c32142e37d85f8842b2e6c5c582150a1607945a08203052e2d72434c5bb0b7207b604b81ec8e8b0f6c1df473f8bde18fa10ac5b90b0621b47688215033e065c5ed8b2909022f4c10bcead08c108562dc88750b7621a43a28eeb16e2085410b850b1186152c26c873f0e8621b42db88771dca0b8c76b830b04e62d745c581f10c7617ac3088ef101ca02e2778c5ad1d920eb42ee85391ddf1c4436bc7030dad3b5e18685b910ea16ec43487451dd62dc410a873f0e8621b477285b71716039476e83e91d920eb476b8bdb17a6132420a83be9da316ec434874510da066c76f8ed09ddb18fc05c85ef0c293b7e2dd8ede9dd716ec2dc81ed84e208ba0f2c1e5003a07b2774c5bb1dcf02540b64ee582fe16ec0c0818316522c34771c0951dbd3b860de81f09d973b2c5864edf81fa05c276ec27b1db702e432d8ed98df6183276bc5bb1daa05b45944ed582e605d45778adb1da7014c0524ec98b720fc41f68e7f97963ab45e94a738b06116a48bc17315dd02160348084921f01b413981c3040123e606086d186360c2a2bcc59b1d921762285c5790b72149428589128be7007c01881e28a1715e42938bd90b6e238c48b8519121e167c26d88f90e2617cc368850b071a0e245548bbd11ff014473f48f98b6e245c2d682e30bb123460738082901317642fbc70d0bee1bfe37f85c08af33b2c2bc47778b761b3e04a81708af30b8c53985b90b6e16b42c18e63122a15e4472851d1222136c2ce85a50dda17dc367850b06de11722bcc5b711fe16ec468877717b2170c2c1857908ea11a440488f9089204340b78ed182ca2ca2731c59b1cc53b3e2c183850802116a766c29717353b2e14c8b9a8b5716641aa84a7088d073e2cc85aa839b07340e7858c8b4f10f435085a70beb17d437b4ec98e1a17dc37685a29d8f04b41544ec58b3a168a761c59b1d793b062ca82b10b553afe0e380329d7b16bc2ed469d8de61a722f0c5b70bc1079e02c81e68ccf1acc36086669d771a64355c70f0d553ae6016802f09dd3ade138822a9d6b09bc1164eb3899e3ac637886f30d793abe00d802f06cd3a261998e889d5b02641fe833307853aae088802d03d13aa613e8ea78c6e1bec32d42d78b760b7416b4ea58b760b5a751c5b71d430b7c2e64e9f8d063a7636f861e9d3701bc1fe8e99870a3a5e287858c9d2b032406780329d27170436386f30e09071e0e381c90b193a462c3845a9d1f01a4746c3a501053a2e2ca85aa9d1302641fe83ba9d0f13442e64e85953e12045524e7781320cb473b4e8387f23a06037839506560e1273fc06901d60e840414e7d87f6132273dc06907f20e6c1c24e7980d203ac1d080809cef0f5c1fb83ba9ceb114c0aa4e73892616cc1d5854d1ce312142e086ab1cdf1c3c37f4e6d839608aa29ec5b30a9a0eac29e4e6b8b1e169427a8e698dde1b1638186c48caf170432b86e50e0d399e25285cc9ccb16cc24983ab0915106e2478486880f101c20d80d69cc716942ec86ed1cc31c3c3864e5f820205aa72ec58f08de16a2215c429085600ca2d1c58f0b45) (q (ReplayFast.packedGroup 6 0x2e234dc7030d353bce2dc8884922b08cc5b148cf8b6e16e42dd88cf122a0b9c46c4ef197420fbc5d44edf832a3b7a76bc0950b763a1607b816e8e1b1c3c3868ec2815302a44334afb962614dc58f40a98da202a45a58203040e2cdc54a8f3111f302fc47c4ae39d0a2a0a0b3c16709622c9a55ac06316de2bec0c88126815302a404447f787e20fb47b0477781ce3c822f5c5eb155a05cc55a45eb82f205d456f40a981522b8c0bf8777005e025476f87f702da21a42dc85eb0a6e3b5c1fb83c29daf060c5824ae385321d0a3fbc5b9118d1d0e0c1818115e117ae0bf818103062c4c76f8af68bcb145c7568f4a81531d0c103816d10d203940548a8d0bca17aa054c7430406039405487f7026605b414c825d00ca21a40a78ef1165e2bcc571808f037a03bc7938ed69de321a4778808f01163bcc55f4ef181ca02a4099816d0532097403288691de22bdc57d811f0c3e1b7c30980b907de0fcc7bf4ef1809e02a40a780e50fee04cc0b6829904ba01942dd81bd1de6078c014802d02de3b5c36f861f1de22b740bc8ab09de3047c07980ef15bd3b5e03286130c7a02e42ae81f68e871fdc0b6825d00ca16e443a87430ab6039476d48d184361fee05c8ee50c95192637d86488fef16dc465471f9ed23d6455f40a98bd202a22f7c0e700fd17a603480eb074a021a2acc3f307de0fa40348f5b0c2e2b4c1cd804b11a102a60b680890532156405485e587de0fcc7ab40a982da022414c855901ca019413085e5151a023c05c8f790c1e18542f485ef0c961a34370871f0bd608e453b8093015117ae032816d04c2023c05c86110bd618ec30785e90c9606f410d85371ee63d5a054cf6b011e098402a8745153e14dc2b085070a122a6c03780e907f20e640548385078a0c741d8471f837a023c13082351e02086c29b8745153d17962dd85b9012e09c411782331e02092401681b71ed63bc476b808d1505156607285bb0b72081c2ac809704e208bc1198f01004600b40188ef10bca3ddc046871f02762bc22f2c5b907d20fbc1fa83c317a203a40cf80d68ab3081c07280650b7216dc7be8f7b07d20fbc1f98f7f0ab217942fc8f81160a04ec3fd855b0fed3e062dc8ead1eb62c0c01b813b00ed3dfe2dc8b691d5a2d9a7bec08f0e3e04ec57b4f7b840e039403282610b7216dc05c860d0c2217942f585f90c763de457b813b00ee1fec3fb80050aae07ca7bcc06504c202e430885eb0c763b827bbc09704e216ec2dc8233036e3b5a7bac1bd1ee714240fb4f7180ca3b840fa850916cd3dbe375863a9edb03cc7924f6b8406081c5434f69847e08e45974f6781d601fa7aec6eb0bf9156603282610b7216dc306863701720fbc1f98f57040e3cf42ac855d11653d5e2dc8a9f1d5a2a6a796c065040e3d5a044c2990da202240728af503063d72044c5bb0b720224046808f16222d0c0cb8f2c9ebb1b4457a806302da3d8c13080b90c2217ac30e8f5d027a2d627aecf5d1ecb018c0904f638b720fbc1f98f6196aa3ab45a94f2580c63c927aec0ed01e63d72331c70f0cc53d7e07180df0e8a29da7aecef116213d6e2dc80991d5a0efc1ed8ad09eb308dc55c4f57807201da7aacb550a122f02797cf2f013d181e37e86069db73b6c13e4e6f8b722c4458f85091d5a2c722fbc5770b8239bc37345db8bee176a7a9cad108ae2b627a8c09101ca019422b8b6f031a3d3e05c86110bd618ec0fa4f4d80ca3cf27a5cb55153e3cf40718ea89e93183437d86049e43024c790474587ee1d1230bc3ef07e62f022f8c687017217c430b4f038c6e18fc2f285ef0bf21a147814f478c2202e27a2c0b90c1a18442f285eb0bf21a04781cf0300f53d0e37586809e8318fc35c86849e7f01940338b529e7b06f40f94f3b96fa3cde2848f368e8b024c2dc87449e7316141544f3786460dea796c77704e200b41194f178b720fbc1f98ef596fe3ab45be4edf812a3b7a573cead178d1b463688f0110d20a5c5738b6095f703b40798ef116252b9e0b6829704e601b42e285bb0b6e023c796831b06160a8c05f817f033e065c57d8f171dea04cc09a807f009a2b9a79ac0771e67000c08f4f31809e3a3a797c6070dfa1972796c29716e93c8e04c83f701ad245e0ba8ac4912305d458946d1852e2244139816d0da23c8c0bf819f0336065c48b4f2b9e5602e2794c6eb0c39245e04989171dba2dd4794805500da01fc0998f1784c22bec58b806301e6039408f8f171e57187437586109e533b7457d8ef5952a018c13080e3162e3c5c09d80f31de93c9e74e811e9e4709cc36888910386024c03680d7054608042898f229e4b02e430885eb0c3a049a791c58307f61182789c0b90c2a3c4613f86618bde1982781c00706e93b76046808f16253b4e0e1805503c522461398093122e01b40b685c50b7616dc2c28583049e3c44448830b061a0a5c15186d101ae3ba47818ed302063c4c5b08afb16ea2c5c13381891db93c7e2ab88c49dbb02341f480930b0616040318edd01c62a5402583f707f202a474a83e106793c56589818915ed3c4e5ba8f13166d3b4e0498ed29e2708dc5b04f0b8df61862781c2971e16012c78148918b8a09cc0498917049e05b405f817f033e066c0cb8f13011e099c78f8f15052e2244790c04b01493c7e0368b3315e62c3c59f80e507ea3be409981350276) (ReplayFast.packedGroup 6 0x233c11b8acc919f08e42ad4891974e067457e45fd842e05dc7b48edd02fe01842fe8ab9112208e42ad81751631156e2db85bb061e23344678f1311b6156c5944891842e05dc7b488908bfb018401d820900ee17f4375865f04fa3e7c11b8b629573085c05f8ad1161e3c7455c4ad182ee03440658ad095cf183405c4acd82ee2b340ce829b172d2b3609d8ab11da62bca466c30f057e23320d0cf97034124560ba8f5a834312ac10b81771ed23b740bf80d10196018436881a10f8602e430986df0cd62b341048915061e3c4c11a8ad116822c3c59785d5057e0baa568c1c3040214640f24acd8172183437d865b1f3e245614d8b8c8f873e6412f8b6286533b7458981bd064d05de194819b02ee085610a826b04da2d3210acb5d04d22ea20bbc0e10652066c7d3821702fe034406280610b7216ec0bb8b5d16522ea45ed8ec9011a02e430686fb0bf208545b88233038a2d0479a814717b1085610b8b29011a05fc0308ec90172183c37e864b017e0afc0de8219046a08520bbc0e10652066c7d382170b7205dc5ad8ba7164e1f0c5b782bf122a0fbc1f98a5595ce2f4248ac7c316de06f410b8b27011a05fc06980c500c216e405c860f0c221bf4375864b0d02087c29b8bd11d5a0f0c5e3831d065a14247ce8bb88f87085c593808d02fe034c06880cb018a01842dc85bb046600c40db81c507862cfc5e8820500760fbc19380b90a0e14243068bc70df61ba20bbc0e10652066c0bf80610b8a16dc1fa831702ee1f0c04680b90c221bac3408a55122a2d345aa8b470baa2b4248ac0d1122a2b341038205166524562e2819b062e034406285b70b7216ec0db81b9122a08cc59985d516d22b46187848113a92b361fa817f00c202347664a6d846a09f23e1c5c50652066c18b83f5042e05fc2db8b1116322c542ea8207061e1f0c7c441778652066c1fa821702fe023c0bb8b1116322c54103830f1f111ba62fc86e894ab034c06880c500c216e42dd83a7078600c418e832d04662d945a18a551efd05de1fa80e102fe018404680b90c261b7c33586110dd61a0430786fd0d1a192c194819b01a603142dc81771d5a0f0c18e832d0e8a2af4536817515a129b6030850906ea0e2c0ba8acc94ab14247ce4177811a0fd40bf85ad0b6e16e42dd82ed169a24545368ba1090214dc4d9821b14aa0ecc1da82c10ba205da176c5d5057e0bb2776c53713650ca67d38a72864f3bb40f941778aaa0c9c19481770bed3e9e0ce819f1f4716141564f9b8a6e2d8a7c4c26b00c2038c7c446e9870a0e1c03d463f8e061ba42bb460b8c1618fa7a5c207170d3cd60308205007601da48ac0d1018a16e42dd81b7037a245277ec38f17491fde09d80e1040e097443b461f9e2e2e2a10bc0d1018a16e42dd81991e6a085c3fb8b5a842f066476f8f691dfa085c7cb861e842f16e42c1808f0122085c5b4461f9ed2065c0bf80610c3e2d8c0708f9b1e9602e27cdcf691f413d2e7a58f9a8c3f3e6c09d80e11f36065c0bf80c500c216ec0b780ed023e187c36f861301723e66132825b16ed3bf67b48f9b0332065c0bf8061174e2dbc070808f04ca3bf405c8f4b8c221bac30e8f4a9dfb066406980c50b7216ec77e8f9917a13bf61f78bda8fef1fdc77e8b428fef3cd43fb8197169a03840ae8add02fe018404782650172184437586811f463e965aa853716b93e8e79a87f701a6031403085b91d5a0f0c5a9831d065a0dcc1c58b4e8fef16e43fb4fa184da2dc27cfc30f05013e761c583749f373b7c79a8af51ed22bdc0ae8add01a603142dc85bb161a14dc5828f99878600bc0b74f359dbe065c2c281ef055921de0308f350d7218fc0f8800f000a21da79ac0610c02188479a4f9787ea3b227cac6df0cd53d2e0bf80c500c216ec09d8f4b023d3b5605c8ed503693e2605c860d0df6196c1404efd9f1208ca772c01501723b942f346518d721942599c5b90b762ccc5af80971df919ee375867a9f2707141294f91862e0ada343c66f0d0d3d267a480b89f1f2d7c15f8b769ed3025c7b34b099ed22c2255ec175157918267ae86089f1b03cc08f4f8b857e08627c4c02d02dd3d8604782189daf163c7b04add90ca3b7c0388add1dae054a7c3c2e706213d9e2dc85bb1f113d2e076816e9de71c44332c7030cc92b7e794862e95bb21942dc881d1dbe050409d8ed715b9219677985c5162a3e1c56f8a83040e2c5c588829705362c6418b8af10276219256fcf871e962b7c034804d1ecd3e1e7798f4b15be04cc58a812d15e21d0c03181250c321bec2fc8f8b150608241038b0f162201640e18b2503d23e1c281803d16353e2e0a78b1690cb16dc2dc85bb10c9182e35c860a9f0f038c03c838d071e2c7458d85131d053d2e58a81051e962c5c1578ef30b7217ac49e830f16320a5c14c8b1102a6080c0738f599e622c3a432c865104e0b9c4164f4b9eb216dc2dc85bb1252265c49e881d162e0b9c7a58b189eb316e440e8b17020a3d647c34f89839609bc1194f878b8a0c5a7c2c81d021625b27c1c38b16353e062d28f7d8b821bbc38187008c8b1b943224f7b8b061162742c0951d093dce36f86129ed304f40a38a7e96132c2409d8aa28b4f163c212846d0922169a2fac5f50d413d862cd85a4811302245a346ad8e061ab27accadf1e9704d414c8af08de31bcc3784f278c2a))) (q (q (ReplayFast.packedGroup 6 0x29ac02a80ac875f2f4c10b8265011a062c03080b90c221bac340860f0dfa192c31282ed075d085e0c58167011a16e42dd888f074e026475683ff077e0f0c1e28031065a085c55f8f67046208d45878ad116a62df45d68207007a3d6c7978bb8961f16e475683f3177a2c3c374803d0c12027a55fc74514db05d455f421787fe02642dc83c3065a0c7475682e300c2085c7b382150172183430886fb0dd617e434086e914da2ea45a94a6d80c20dcc1bd838b0a122d3a10bc3ff013216e41e1831d074e01847bf8b2f0d021bac30882170171223e0c58167111e29b41f985fd07de2bcc22b80971ece2bec7b187f716fd29b6447826d0316059c04680610172184437586810c3a29b47b48b69174e2d9c22b8af701e6048409f8b6c974f3da41918b2f80c20dcc1c68b6c94db223c0b38b2f174e059c0c5826d011a018405c86110dd618745368b3980c22d4c22b8af501e6048409f8b5894db025c136806101721844375861d0c1a1bec32d85b90b762ea422b8f1d040e2ce4536823096731844375863b00c22ce278ec06117062be409f81249753025c30886eb0c76183437d865b04da01842dc85bb16fa081c5d48bb984da09f25d3c26d011a062c03080b90c221bac31d868106de2e9c5aa8f5516fe081c0f9801306f52e9e046806101721844375868106462cfc5d38372965b025c30686fb0bf201842dc85bb04660714596803b041201ec5d3c38d16b12cfe19180610172184437586811e892cbe136808d0316018405c86110dd61a045b48b43165e2d9c22b855a965f018479b488f82ce0b8c2c28b7117a6025c7b3888f0bfa22ce22b82ac911f2dc404b8f6705c608540c5808d00c202e430886eb0d02223c5e584571eda2c32447c323075f0ebc1c68bd8875f01841b942eb84be09a45a341678b720bac0b38ead178e0ebc59788b3174e06045ed888f04ce0fcc0468061037a14247a5832691672cbc046818b11652cbe06d8b2e91672f6c13385b91d5a2f1c1f9809900c202e430686fb0c0a2e1c3a283f7159a2b621d7c2eb17b616e40b38ead178e0fcc04c808d16de3d9c5ad826b0a120ebc31b8ba7031622ca1d7c2eb075d22ce04c8f6716b622cc2dc8ead178e3d2c46748b38b723ab45e3838b1cee2ee20b3c2eb02ce0ebe0718b8682cf0bac5ed8bd107de0ebc5d3863716de14dc0b3888f8da22d6a0b3c2eb17b618dc5b7808d02ba16dc2dc85bb170e081c4598f7902ce223a31bc17700c216dc2dc85bb012e3d9c138886916b608cc185823504d606dc0e2830d167e08140f886370df6196c13d8b86875f0bac5ed83ef011a01840c5826d0172183c37e86250c961a3478e8f69075e2dba78ec2eb17b60fbc046818b00c209b405c860f0dfa192c5ad8f1d16de14dc15f81bd043d3c761758b5b17b60fbc046818b00c22e1c1038f1c9ef71bac3408f369e8b14241bd4f1d812e09b4765c0b90c221bac31d85b90b762ec676d8ba9846a08c459cc1b703e12b3611c8acd0cd52ad60448b4a8f7b05b45d447b98c3a2ad457b829916c10bae2dc82eb1d5a3dea374c06116ba2f2c5c58bbd040e00f41c5807a8cd700dc04f42eb89023e5c0c6808d17a61ba43dc8b6905d62e841398f831e890bae24087b916d21ba412c8bd31f2e06340468061057e17545bf80e30172184c36f866b061e0baa3dccf97011a0634374825900c212045bf80e30172183437d85f9018e3d9c5aa820717a609c45d085d50c2a141c7aa8e83176200f403d838f179d185605c86150d721b842b146e989022f4c7cb818d011a05dc03086e916d2099c76587b917423e0c05c86110dd618ec3688b388f732da42db85bb057e17543de87b91e3a035a765c3f91ef51ba62408bd31f2e06340468f831d961ba27c1c0e316fd3d165aa8b7f040e3de259cc2671e8a2d52374c0610b7216ec04b8f6704662d540118031036e07141358b390172081401d860d064e1bec28386e91ea93d160308ee1040e2dfa765c0c909022f4c7cb818d011a01842dc85bb1ece08cc5aa81b7038a09ac59c80b9040a3b2a5b2cb6501712b4e0ba8ad29d9b16e42dd80970466008c7664f1d96fe2da417185c50b7603a418b8f1395a6094c769c23911993b362e285b90b76025c117823301ae07145c64ec980220dca73fc23701512e5e20b80d6971b03a412b4b658c223d7403d4b2f8e8a2b62587c74515b505de0708176922b24542fe4a7195fa2c1417683b4875f125415f85ad0b6e16e42dd85370902120c17689bb043a087c1d88a710ba60eba57dcb0d07de2c12579cf7f07de2dc2568c5b91cfd12e62ea84b8959b0f141df4ab980c204ec09048db95ba185e57d8b28876b14dc1da421784ca3e820d0c17515b105de0bb81a1042e1b445bb42178342187c10b43af838206fc2aa85f685db099415f8011002605a41d7821e842f085c0bb8f691dba06845af826502fe018405c86130dbe19ac30886eb0c3a085c0d08b1502ee05fc0308b8b05da2e1c0ce861715f10bb67b48b5f04ca0bb2467c0611e89224618e832d1f060dca2adcf6d15ed068610b81771ed23b740bf80d1019601842e281a10da20c5c3e1855b046a093c12981c30e8a080428985fd01723c4c308830f0dd62c64448861d0c2f04ec7c645fd8c2e2f2c1f58bd28ab7085c0bb8f691dba05fc03085fd0276051c4488b6d0ab6) (ReplayFast.packedGroup 6 0x3c4368821d02da059c044808d02ba05dc03085810b6e16e410c89a91686081c45788ab0aae22a428b836f1efe3d4478a8f4e843303c4368821d02da023403083fb043202e40c68618843305dc2db80f10b760354185830d02ce0fe41fd86d1043a184437587b902d2293c5a9416980c2081c44740f182ce022404680610b7206041768f690f8602e430786fd0c4a192c34684b90c0a03c43de8b9f1d5a2e8423e8537076a0ecc00983c5043608d411c8ac901d202aa078c7e10f86060404685b90b760afc4d987b102d2003c07880f3043208d411c82371eb6156c53889150a6e1ed422b8bc08c0b12e40c0808d00c2059c1768f690f8602e430786fd0d1a183437d8605011216e431d87bd0c6e2e8404c874507ee2b34564463b89720604046806102ce0bb47b487c30172184437586810c1e1bf43258625011216dc2dc85bb057e26cc4da87b102d2004400780f1043208d411c82370ab6155c1bd455b95de2b6c5a0805914a112e61768f6916c20bb47b4818102ce1f0c7b4808d0536156a176c18102ce022404680610b72085405c860f0c221bf437586250c961a3431d82ed09721ba45cf8b4d0f7a3ab41038ba11e7a0ed428383211d062e72374c08904221f8410a8181011a16e42dd82bf136605a4007821904723d6c7d28061040e3b8225cc2ed0302023403082150172183437d85f902ce12e45cf8b4d16c6081c3748e83173a00f477e807a8dd3025c2dc85bb0a0e23f225cc2ed0302023403082150172184c36f86b70c221bac30e80890dd22d7459c84b88dd30bb40c0808d00c2085405c860d0df6196c0b380890b6e081c7a785070dd222bc2dc85bb0aae26cc17382808dd3059c103808d00c202e430686fb0bf22f2c5348e8300f62ef41c78bd885db06040468061042a02e430886eb0c76183c37e864b0c4a183437d85f902ce0dbc17686e9057e2d343de82070a123cf2374c5810a2e022404685b70b7216ec4d989b50f6205a44d8800f01e2155c10c8aef0dd208d411c805b15b6294607480a491fb0c9c0db8231046a3b6a176c181011a018410a80b90c221bac340816711fa2d745a18a4f05d912e625c8b5a949f035459648fd83020234030821501721844375863b02ce16e42dd820711fa025c5d848fd86de3dc45b84167811205dc2dc8167171623f45be8a6f07f226a45af853712ed26a61388ecc91fb1b445a38b8b0b8a16042dc85bb06de142428b8a4f136222a410289a9042214dc1098b7f11fa1d1412949a996be09c45994167811a01845bb818b171609b405c86110c261bac36f861d0d6e059c5be8b771716062c0448a5109722e1a0b3cb77031602340308b8b04da02e430886eb0d0202244d48f6916be059c1c68b8293532e2c4d483fb05d929be2dc8ef494d7081c55a4a69800a023403080b90c221bac31d820703e1294622b8f1c93530dbc2c085170b6e2ddc5a38b8b170e17542848a5082cf02340308f990172184437586810c1e1bf4312821101123e3c0b3421d842a08745cd488f81aa03242dc85bb046608bc0db82351e1119fe03d85f90df619fc1b947e187f61f8444789a9122a1ed24d4c3f9173d24562db85bb057e17544da488f87f22f2a3f0c3f916cd1ed62dc85bb178e2dbc5ed8ead057e3bb45e8474395be06d231bc3230769186631b8b6e8bef098c770447d8b72025c7cd87e0877f0fa448a43a981320efa0b3cec902d1048603080b90c1a1bec2fc807b000a0c9a044c0e101121b440448f6908fa04842dc8b9f16ee3ab43e18ef10bed022623e81670b6e05dc1d484c90996057403885b90f6a186410e888f1d5a115c3a18f39161202244d48f170fee2bea4d4c08d00c202e430686110df61bac2fc862d0c3a26a41388a69040e3de403b8f3315ed29a657c80f3157126a60bb85b70b760c2c18681b4911f160c22e82991725186623e81210b722e7c30c8ead1de11ed609087bc8c3308542fbc47d02ce04840468061173e115c57e8ba501e6062409f8ef688fb0484046806108fa1ef436883f316ee2e94130838d0302051c003c0b90c1a184437d86eb0bf21a0403c800706e511f61d48121011a01843de83f305da087434086eb0c22060405c42ed87e60dbc030847d063a0c8c2e98f5505da0de22e9c5b90b5b02641e1447d87e601841b9837b071a14245ac43a987f6059a10ec26104d62d1a090c0e102410706312864b0d1a0702090c12102ce0ffc2db8177099216e404c83ff08260efa10bc38d07162ed2090c18b02ce05dc03085b7043a0fa426484cb08fa085c5e08457160a2f3c079813f0242186437d862d036a0c3c5bf421782ce085c10e85b702ee0fa426482bf0b7216ec1d483ad082626a2241c30f134511f61b785fc843b085c132818b02ce023403080b90c1e184437e86eb0c4a192c346861d043a11f40e08bc108ae2c140798121027e2f3a23ec21d042e0994046818b00c202e430886eb0c3a059c03083af01e6048409f8bd8875f2f2c22b8b0c864b062c0468f6c843b085c132808d0316018405c86110dd61a0430786fd0d1a192c31282bf02ce12ac2d683af038229bc176821d06e50bb61c68bce843b192c0468013064a087c24a85331ce1070615f8265031602342d685b70b7216ec241847d05da14dc1d8821f0f6a08744dd83c50aaa06ec0e081bf046a174c04e85f714d2)) (q (ReplayFast.packedGroup 6 0x16ec05b8a9f16fe2da41d6830f057e012c07389a513462f4c2ab83c3134102de05985c5062e086405b80eb00da3a3210ec1c303d108667b4808908fa2a4210bc37f08b902e605c86130dbe1adc25941c18ff6087a059c0b31622019458f809116320bac58a818501ca2ca41f780b90c1a1bec32d8f9f01122a0c07582031eb106de0288e78816702cc5d0808d03023bc45bb80e5169a019412e80b90c1e1bf432587bd01122a5c03480eb074a06dc0418b63003207020dbc25d01122a5c0de8537043608d411c81b6838303ac03485c50b7216ec1d28f310106007402582570461068603481a0836f3c8456441a1809e020a059c5c50b0a0c5c0d080b316fe0c3c10c8bd1033a0ab2059c1a1016606747d140b38b8a0c5c04480b315222d1c30f8b8b170e019410b41a18b8a0c5c175818b011a02242db81a1153e2d545bf8bd300ca0c3c07281c1012e08645e88ad301360fec26481b70c621b7c3098559017108665e985b70b7617544ea8165134907065bf830f01122a7c03485c5062e09d45b483ad057e024c073816d077d06860e082190166068404b82eb0316023404485b7061e039410e8b5d15163d8c1fd84c9036e18c436f86130172018c79f845715e90876072830f012e062c04685b700ca08741f780b90c1a1bec316832507f606dc264432583160234072806507de02e430886eb0d0202241928a7f08ae3cdc54d421d80ca039418780970316023404485b715520fec26481b70c5e18c437586df0c3a184c05c83eb075e03cc09341b78996039c0258069036a04cc053840d0101068625582eb01ca2af40c5808d00ca05d456d83ef064a02e455886111ef63d4a059c5c5062e02cc1da80890b6e2aa45718aa5061e17544ea40b38b8a0c5c2db81b7061e068405980650f8217545ad41a181660fbc10b81a08433171418b82eb01122a445a3861f171601a40328217170e086402580e702e2160c22e80891522012c034832916e90866032818b011a2b1406e80b90c221bac340832515f2115c79d421785d6062c04685850b6e12042ea821713aa0ab40a68855036606c425a80b91ee61ada0e0c5c5062e09d40e0821908fa01a410e809301ce05b210ec5c5062e0bac10e447d811216e42dd8aa9151a14dc15f848283830bac2c285b70b7216ec25c8b4716be3e3c30f8b8b0f6626ec4d985d503822e1c37e82ad0c72115c7ba8b7c8787148404143bf8b7626742db89a50b862f4425684d3133d0eb65b48b7f0b8a16ec789421d8b8a094c5368917077e0afc10e85c30b7216ec18780e5119a268c11c871f07560eb42f5804f13360c941f38ab1029239e21dfc0890b763b4c53b42ed8c2602e210cc5c5062e086417683b5809601a42c28217055a0ca60a685ee85db17142dd825314da0afc48b821d09023b4c56c421d8b76087210cc0890b762a345488ae3057e087210bc585054906de044817514ed05de011801d02e30e74041416d87f6035a0b4cf49013d059e04180b7809a012c2f540b382ea2b6a057c61710c901fe0a4807e8113022436880b6811308640b3809902e202bc05980b7011205dc2db85b90b762c4458a816d162609c41858233061a00c40b483c282db022458a8b11040e16e40b38ead074e02dc56e858102da145c737888d10e61d147804167843205c405780b3016e02240bb80610b6e16e42dd8b11162a081c0b3809710d209c41198235061606dc786417182ee3ba405b821705da08640b885b91d5a02dc04480610b022c4458e8b15040e09740b6851707e6142419487591eed05c60bb8ee9016e05c4176c29701122c5a0b8c171042f08640718089162905c610c80b705c6022458a8b1f162205c41f787bc82e3081c0448b1f012202dc7bb8166816f022405b8219163102de23e80b71ed20bb40c285b91d5a026404481770b76160c0b885fd163905c62dc8ead013205dc2dd8583042e1794044806102e1085e04480611dbe05c658a8edd1652038c1f980b90c221bac34083f71122174a05bc5b908fa3ab4044806102e202bc05a80b707fe174c1da831d065a3b7c58d8b15163a2c4410b803d040e19fa0b8c2eb0b7211f47568099074e02240bb85bb0ab629bc58e8b5301c63b7c0b8820701ee0efa2adc47d0b723ab404c81770b76160c2ad85fd9dbe17960b8802f07860ffc230455b85d60e9c044806116522c545888e6f07e6038c10383f70ba60cb458d838b02423c0c00581f288fb156c10a847d043202245948167162a2c7c58e8b1101220fbc2f2818f016e115c57845e5840e038c04b80611d9511f623e855b9ed208640b344b996fe2d7c29b8b8a88fb085410c836f0bfa02245948b1f162206140488089162a038c59f43bf96062bac09b8876876b160c22e43b387562262176cf990f862d7a10cc1771dd1059e04488da81e33bec2fc40b7831e064c5858edf164d0226070808902ee03c41f480b702ce05b4368861f07e63d8c4d48af3040e0bb20b3c0f1011217142dd81670c3e086415f8317043b0c3c4ce421981e216e477887bd1d5a0fcc1df416781e202242c28f970c3e059c1f983ef15e6025c7b3821911660efa10cc5b914a9059e2e287bd16e2025c7b38b5d062e081c187889281e302240b380f102da1b4410e821914d60bb603080710b0216dc2dc85bb111622bc4558557042614dc2f288a88433) (ReplayFast.packedGroup 6 0xec2585c09704e2035a584c0ef01e63202582c5e70bf52c0e0318ef695fb017457dc50303d12be602e803295ef06ec11e8f6095eb096c0dd823704352bce06a80c3040200740414adf87fa2b7a578c1831e56049235ec4970d7a133a577c2ef050e0b4a575c4d709e92b9e25185cc95c7128c223411b81ee1b3a08ac11b0036045256fc33307090db635486d886cb0d9400f836c95bb1a5430f4a7b8a9629ea56dc69b0d8a13cc2b8843a95b30b9c1634ad386ba1132568c12d08c12b361ac8ac9884e112a562c6190d1a14fa55fc42708912af61ae8504957304b41534ab5844e0b5a558c4df0a852aa617182d4954b04b422d4aa39d62168a54fc4ad09112a6e34a86f70b452a6634e843c952f166c2d14a9584e20c2a548c6ef0b451af635d86bd0d361bc421e85690b452a3627184e100652a2e2b585a2950f0b742e64a6b892229aa541c68d0c3129fe113854494f702440478a6c94ef3df42d14a738d5e1bc42d14a7187f629be20f80d694db136429f4a6b884a122a534c0650d0a3d0c39f8f47001607ca52ac09107de1a9a528c01b03c5293e02b80a693ab01640f449b586ea03c403d42e984be0c3c17449b389ca150a4d8c25f061e3c9c10f82e89353037c1e3804302d1269607880789343267c70e838f1c2d267e1c5838d1c31267607080dd17e1266e02580a6922f00840b54915832a3b8a336c18f1ec911e60c180ef1eca11e43368622875f13b41d748fd89de163231cc295066b0cdc19a858c8383023c13282bf038112de31c84b691b70fe41c248cd884e111a285c1b91e6a142c0f848b380d6066c06b46e780b21b9a457c48f0bd919363268f2905d522ae1338f46915303542104899850e3a92449c4e50a9116ae21385aa91230c7c1b9488f853e1632446c4df0a91222e72d83f51cb121ce0758f048fef03ac74747e1894e11223e1c03103d11f060e381e88f7b0fe421047b981d20f8c05341eb83d61ed601883688f67012c0738e8e8f63129c2e64759838e07aa38fc32b07091c3e195839706d51c2e74e8f648e133a4c27c47078a060daa382c6ab09091c0e1f185cc8e030cac1b546fd86620cbc2c646fb80ee21b430b46f3897a177a375c04d1e091ba630f86a1099d049e31e8e9d024d1b9e07a86e582960442371c13b0c2d1b867a083748c9f193c7ca82e882d3022c0b4432780ca0c9a36fc0651e9d176e2d785da8dbb01bc74c46db80ce3c0a36ac1831e351b4e1998e9a8d93023c7c546c780de3b3a360c5af1cc51afe02c8eaa823f060c08f417180de05c235cc18315711ade0c187f68cd7022c33546b381122b8a2bcc5af0af101ee030807a80ef018403b407980c201e203ec06100f915062d885408a7f16c429f453b8b6214ea29cc5b10a7112262d98488890b16cc24244f78b2213da27cc59109f107c603281f0813f022c04f421b811e086a1bbc06706ed0dd60338374876302441d8437380ce0dca1bdc06706f50de6033837883ef01940fb41f380ca07ca0fac06503e9049e03181268247018c091412580c60492220c593088110fe2c9843e887b164c21e45a58b1e16922ebc5af0bad0b0e2da82c2891716cc24544878b66121a20dc5b308350b262da82c8858f16d416342c58b6a0b122d4c58f0b5110ee2c9843a8bb316bc2ec45dd8b5e177227dc59109f513ce2c884f289eb164427a407f80d601fa354c6f30d8d1876381861c8d271c0c34946558e061952314c7030c5118d637586348d4f1bec57346758df61b72339c6750ce519a633a86688cb319d432c46478cea191a315c6750c551a8636086be8d2f1b0435946958d821a82348c6c10d2d1a2e360868a8d1b1b9436d46898dca1b4a340c6e50d2919fe37286888cfb1b9436445778e1e15da33cc70f0da919be33786e28cdb19bc354464b8cde19f231dc6b90dc118e636f86b68c6f1b7c35346318dbe18c22f3c6fd0bcd18ce37e86788c4b1bf431945c18e16170230fc7090b81187638085c08c331c1c2e045ed8e0a17022bbc6e70aed00562f680148bcf179c00a45f780ca17da30bc0f300c63baa309c0e700963c12308c0971d69183e04b8eb6877702641dd40ad812602b21dec09907790f0604c83c08a8b16e42a2420180da0802119c097046508ae04b822a845b025c116422f812e08ba306c0971cd908c604b823085ab16ec16a45df8b6e177a2f1c5b70bc511262cc8448870b01bc1c2408180d20202043c069010d029e04980a6814b024c05240ab812602aa282c5970a09113e2cc844e8897166422544478b32111a226c5990899151e2dc85468a9316e42a445438b72150a041c06901050b662dd82d885a716ec1694605812a397a0b5c09502d505be04a816e8bfb02247ab45ef81d63cc22f5c089155117960448aa48b070224551455b81122a7a2acc089153512e60448a98896b022454844b381122a32241c089151511f60448a868787022453d43bf811229da1dac08915050ebe2758032875b0c3c12f82808653038c796432585be093a175c18b00ca3e3210fc6b90cd908662e5831482cf19bc348407f809a01fa059cedf0b0602ca057c0af02ce066476f8a7282cf3ba4057411f81de04d408f40b781122a52059cee90332116a057c0b31ed202bc059806d011202dc54b80eb02ce02241d28a96816f171418b80b31ed201b404485b70b72)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1428c87ec8d7b13642a584f48d17161c22e43138042005c08887530e8e0c4c345846f08c61f62345c06d00d2310c62a82030d790c4e035806902b20e1c06780bd08421d1c2538313119a0cfc3df846f0b520e4c34586f68f7f06bc3df4313870e033c05e8421094e3c242cc85cd0626033c3a380cb00d2336c2f084c918f51dc61b881f28ea71dc41c6875319b93396134887699c7140c4ea4cdd8e8e1e923b8c74719b61d1c037806d1bf63874103877099b711bc23187d50fb11fb63a987ec933b129c55f47718ea61d7a305c025002e16642cb836b15d1062606780bd08420f14036801700461dc46878d471a520fcc07182070c1606246a183d907b6173464782dd0116336c11f81e31a0906260368d0f0a1209ac1f9806b19c6033c05e8421078a0334065805f0042008c0488323076214bc29b8d1d045a08d476d818902d633da305c06d1a1e351c284826b07e60f1406680230c16350c19183b10a5e14dc1198d1c8c1701b46878d29040e038c6a3826b078a033401183db191e022c672822b1a3a08e47a6860b0cd51dc61e283d707c20f7c2e68cdd0ee2352c66e809107d62674672c0cb004208d43678cdb191205d46784cdb80d6017c071820704ba3b6c13e865d0c0e19ac58bc18318fd1dc6036806b00be342c66d8d13190a038c58b83eb006e1dc411a818302d11dc60368d171a260334011822b0a8e342411c85370ee13376036806b00be0b744ce8d0b19b6344c64280e103062c5c1f5803702d205d411c8ced059a34224cec06b00be26746748d311a9a3264071820704ba04ec0c1809107d600dc78c499d80d601a402f83f319ba26746728d2d192604ec0c18207011600dc76f4cdd8a1209ac1f980cd00d6017c011809106460ec42978537045a33746438d19006e036c103813b03063b7e03b8f5d0ac135b609d8d6c8ea716a476f86f68e0f009400b87068d7b1d7c35e87529d9b01bc0368ecd1bd1329e0bc8173194d3c6e09d8ce695a7109c2538ad29e2f166c2eb4f1584d22bc22f8c5f106f53c4e1738ec29e1b008400b81109df3062477c49178196245a784c0cf019601a42db84c90bc93c165f08f0397ba05d45fc4be182f205cc5f04efd802600144da4bcf8aa62f3a77bc5f91df60dca77acef51b6e08246f14ef5840a3bc61038dc49dd701bc0368069188236ce6d982091bc11d1e74582b30e8d307e101820518a91f16037806918fa142463947478e8e1c8a3a6c0cf019613223a3c5251d8201a400b802303d2307c3e28eeb0e8e1d341018c548e8f08143a34eeb80d601a46af813b186d1f163ea852b0f89307e00b80211dda3bac60f4eed80da01ac0348c4302763592775c7d5022d307e036806b00d2307c609814519b5307e0368069027e04e45fd47d580de01ac3e4c42708b91f163e2846b08ce1f223e2c7d508e21f1260dc06f00d601a460d8c11183e3054774c5091dc7080c3ab4c1798be04f460b4ee1826a305a66fc13b0282337a093c12703ed1d363aa81b30e993b7e350849b099d3b7617882db062d39a673487229da701b40358301050e0ab2767c06f00d601a46b7813b18b936f610382051b793b36037806918ba081c70942e9830a0ba2765c3351cf521b643681248db71b6c0f94ec9850e3ade16e82d49d6b0c7c1c483729d6306e4755c26b03e5020602580e701013a5600f8025005600c4215844a8d1f3a541c2463b8a262d1a2b0c26101be3d1a1d8c3b10ac218ec3474e9b885a0cec2c6466f803a0442320c0e7010509e60338509012214dc0de827903e619bc320427984f2086c329866f8cde158213cc279174b2e942b04e9986c601642824e8d8c321a3429c4e798d1a1ac2577c2db15dd39c640c810b12d139be0128017083239b620983689cd3042c3c44e638b760b6c2e64e5f884e1632651c5511945396e02680849cb30d14713c4d909e5386617b85e299470d0c27944358ae210d427c43cd879a1a443654bf1844215125edc555013a1a0630c868107a9121624784ad09092f662a981d904ee09125e9c0570159224e04c809711252f467138c61071638ba5e7c1d909f52f2e1918ee4978f1a5421d4bc18c3a2ef637785a8977333cc0ba8c8a976b163c7c04bb18126006404b802903d209525d6c2df16ed2ea62518abe974f0fbc30a4ba58c763c9a5d0c5970b992e7e212843c8f1b1c94085878c973b0eac29f4b9b890e12ac2ef4b93806e01da5c5c4ab090d0ad615a8e8a970f186433e84f297071a3429d4b7f89ba16325bec019005207a2541ca830a752dde049809704a52dd62da861c96b7026404b8546914f229c5ad4b718126229c049809516b52dbe650817919e52db625e84d296d312b42434b67806e01e4304866a96c70b7c18d4a99953217b25b0cadd08752d7e6cd8b5d82ea33225adccf502f2328a453c17302ea3232450c26f0396080244bc8a711420d0c44b4b59825a109c223845b08ba10047404b5588021b725a9c6ff0cc60b0a5a7c1d103a616325a6c08f04b63c9a5a3c1c304012d0e1f783230a120dea5a0c13f02492cfe2cf85d89673071411542c18b6a0b0431f4b33809e0202386c70d0dd92cbe73485a4963301ac58c4b2d89b213e2593cb0b01ae025475249a5934a0dca58dcc95027e31fa58cc06f08bd2c5e12e82611a2d2c5611c89a8961f016408b4b0d8a6e) (ReplayFast.packedGroup 6 0x47e0448139026e00e41c5838d01de01b42f3899f1bee392c194825d07e614242fc8f0b0cea047c3368bed0ac5179e01c8139071a0e1c06780bd0842022409b810507be2afc036806b00d21c1c77a81530e3904e604485e7007204e4082806b00d2054c312805f122e01a45f04625871204140368069159230fc39784690e7a147c688873a8bcf022401c810500d601a42f381530c4a0fac63c87d51cee1cbc63583410e5a05e41ed8bf28c4b179c0348089020a01ac0a98719030601b40348c4301de315412e860b81ca2c0a2f3c13501110b2e0c180ef1ec9047e0c88f64814b10845d4836680bf02f400b83e1014d00e601c818300d601bc0c089171aa500e63058089019601bc01082cb0072029402f816b194d017e06780bd070e10840a0806f00d6017c1ed83e3023e2c045df809116f62f241f78002823f01bc03485590b99029606780bd070e108403780690ab202240368b5102f21c0c65b40398c160224037806d014a179c0378039040e05e466040398282038401c806f00d6017c03b85f91e1605e408f8c9a8bcf05e465b40a5819e02f41c382cb0842182c04483e107b602921b8c2051b810b2e05e801705960dc43058089028218bc7ae817900de01b465b832919810b2e265860b0112050407080cb00de00840da81790bce329c36786250596332c1878cc08c4b022430585e702f201bc56780690ab23a1c58c45e782e6032c05e8021002e029c1f0816b00de368c1c78da6814b02f400b80a502e605040708039019601bc036806b00be0084125824d05ba1b3c6d28d811b1a368c6c38d5306423cd407785e70bf5182e30580888bcf023c0de85e68c1701a403780cb004205cc0b58c268a17129c22743718826029a189c1b903e10b362fa85a883b7076c62e838f1c45076e1c6838918b50226044818989562c62001c0e3040e09743538b030bf2000c03b4089870e0624305865d0a160e2c1c6808917ca134472440898cba142c1c6838b00da01ac0448d751bee1adc4cf408983121974285838d011201b4035802303b635ac6b28ce3040e09746af82cd19ba327411f8740859b01ac1c6806d1aca06e407080cb00be008400b82dd023604446aa8133011a060479a85f91e0e1dc435341db83121974285838d06260e1c065806d004a005c01183711bc6338c070813b0306371401d820503723cd42fc85fb0bfe19243128631036a0c34166823505ba076c08d84f11b2a0da40ba83e119850b360368de319ba0b8466182b902ea36541668e0304c62bda1b8c1890cba142c1c6831300da008c07183711dda338c0c18db70076082403b85ff0c6206d41878df30daa0b741658cdd1b1205d465c46d5819601b408d86fb1b110dc632e850b040e097463d838d070e009400b83690a32140c3ab871b06e2142436a8dda81130e1c1c5838d011230145d94089811217323a5c2631e99142e32e850b00d601bc6bb806d1bf61adc70e450b80d601a428581591d9e3b3438e450b8cba0e3c3058189173e13441c38025002e104c285874b0ea239bc1b385190a4a2d6415b475180de01b403587508e9701bc036806b0e961d466b986b71be91d2e2098089019a01bc0118c0519c639bc6748e631d422fd427e822b0e961d043a88545013a1d6c1098cba8a1701bc036806b004626846f08d691c42338c09f80e104d63704102850a97eb081c7754b9f870e01bc729838f1c8a2e7c2694bed8e1a3b5a5f2c025002e111425283668f8b1f54397465d8c16062463d87c5070e01bc034865d17ca33a45f7838917d92f96037806d00d2009400b802306d233a45f78be519c614645f48bf51dd22f8a32ec7c500de01b4035806900be022c32e8c41182604f406e8c3b188a09841f98af08cbb1f141c3806f00d2009400b80231a120da42788c1b01ba338c61a8c5303720104101823f04ba076c13e86250cb9306e1c38017004a0da40118ce30a32306c3cf808b00d2017c1b8850918ae30e40c180dd04ba080c11f8eda9a1301bc0348d0b1a1231a4688c50918dd342e03780691a163144687c38918a5342e045806f00d601a402f825d01ca34246348c1918de04f40c183f316061f64008837a9a130e24065806f00d2008400b81750232309c3028ae28f8b01bc036806b00d2017c6398c1d1886060c6748bf3011603746848c6b063e31543e28c7d04ba0fcc2f84d0980d20e1c0368c43004a005c011836919c6146461b8c550f8a3b8a674c0bd002e029a66ec0bd002e029266dc42715c531ee209860a980b009400b85990b2e0daa5cfc025002e0f7c22283668fdb39fc25947e789222e7a3aac4a71199182e1898796831301a40378189180e0e1c3058d49071e35040378025002e2ea41b3891707c21cd667c81751921182e189818900d201bc603806d1a221d5469541898e6a0e341c583870fce182c03483c303111d5610387548fcf0e1c39a838b071a2ea401280171a8a0d9c1f089170f7f32540ba8cfc8e6b01a439a874718160e243df8c048e6b0c4c39a806b00d2054a3a9c68b0a2d1cd60348753071230143df873508ea1f9a3dfc069070e009400b8ba906ce0f8448b8f028ea701a4605431380d2132c3a987bf0626302a3ecc6831e863a747a380091ec90c4e26583128f7f132c3a38cda86271d1c66d83130ea601a461b806d18861d1c00b802303d2)) (q (ReplayFast.packedGroup 6 0xf4a6a1c41307510f4e1e98b29093e164c1d38977134a265c4c488c71a86154c37f86ab1836104c4c04b29893e00fc7374541821620821e9c49f07a639bc01f85411d1a16c42c983a71b4915062a78e491cb10f4e2d8849f0b260e9c746854b07a617b4354899b0a8222646a385210826252244cc52112a5150624f85b10b26150466543d38a9613c42d8849f0b260e9c1d483c101a600bc594821111320b746b28ccb0bda22ec6a683d29653127c5944e8d8b62127c2c983a71cde00fc74686ff0d5639fc4ba898d1836104c4be4e8d9cb239fe19d83f70b5939be1fb83a89a87127c4d28d4287a716c4737855712ba0f4c4c34e6f8b62258c4c683d3893a0f4a72fc4d70b3a39aa72cc54b0a9e230a725c46512fd392629288c89be714944cc4b618b262d826d9c0ef0bcd345e68b89409b4b332c2f686a91b6636926edc1af034e205a6d9c5210b2633a44cd8db303b221ea6d9c8c90a5622e26d2cda51b66155c4c8852b133625326d9c9930e8222226d2cf1f119515062a58541082626142ab897e8a83164c24f85ed0de211942a08d47893e164c6a34a29893e28a26c6c5b117692cb62c78b2c87a70d1c2a685930c3e17b458e86910d520f4c11e872c9b0f18643468d7491d7152c475433b8062007c19d4d7589b6155c29c4d738a9e153445d4d69868e18fa6b2c34709b216c42c98d538bda1aa431f4d4d8d5214844cd89429a8f119458943d18c3e1a441e84a2989422552484c2db050e0bbc16a48ed9212154c2a888ec921324242aa8a2891d7153c2a688ea8487195c1214d438b26231c4c4895f0aaa0d1c2b1c09d0c3e1a441e9433b86760cb42b143678a0a149c1b34d3180aa029a696c4a1142934ae2a58b2c9a5315342a5895a9a3b01544214d178aae24ea689c54d0a9628aa688c5571995342e2ce85a495bb2b7422043bd86660ff41de489982d62262684c54b0c3933fe0ae848899d316c426c854b19bb3a4c27a403f807e0b741ed8252999716c426c854b1d192a1e2dd8a86998316dc2c64c7b835e069c42b4c5b8b5614b2588c4a7084e2c42580c4a716011b6636c86a91c4d2f7e2c7859113152c461eb844696030d742234af781d6020a562c02f003e045a2a0cec513250096012854094db10b401946b18a9629b22f2c12d08bd150606785ac807f2f7c01f8540878739e4245403f8b2e072c75683c5046a149c62d80c101a2035412c8ee70b5a00bc00f833b065a046404185050492091c1ec85cd076a0f0c2f28f3f096a0efc7af8f97030200fc0b44541839608441d38ac50b262c442ef8af7163a24944ba898d02ca29ac35886b50d1a19a416382c905c60b9c2b982831272150415282ad0baa0abc48a81151ce233fa57bc92912ee31ec0b286b50cd22c041638af719770b8c64dc2df062d2c462c98acf0dfe1aac63d8b1d162224940b2897498f724a44bb816514d5316e119803118af10142d64b5196a21c4a622c2a71877065407e816a987316bc5964bdf880a2f7a60dc42509090a3e019828f183310bc2c6436d8a9613641b6899a980b06bc4c04103825e10bc0814bf580ba07a25efc2dd0b762f7c11185ad003e07a416e83db04ad2f962568bec97bf165c3054a738b3629ca5edc10b0b4d2f2600f81e8977f16542e6453f80b2095a1b6c36d0a7d1c3638685a2973f07142824b7b83c214125a8c6f11dad2d362c7859312dd2cb630e86ef1dad2bc60318af09623170430c86690d1a2c42415c1a910551e1601c87849653164458e41cb839609bc1194b1f9de61762562c96912da2b3c2c88ac4963b16c4562c54b09b22b12589c5af0b3629da588c53f0ae613641648924960324a456c899695ef24f42a58938959f16d42d88928953f118c2328950934b16bc2d88996933f1194233881e87630fbc1d8427984b609e223cc4a117b507060a184788317062c0e0456181161582396c54b0e59266e2a58e58922f166472f4895891e2a7a364c2650d910eb607283ac8d83163c3604847833205aa421c0e9014d19ae06d866a8ee302342dc8091163e3ab458e808f16263da45888b290b021dc2320c04b0c811f8e0cc86048f73014c3dc460d84de18323e6c5210f991b6e28486da8ee3142428b87a08eb716bc2d987e28eaf0a1c152475185ee17823a3c2e30bc11d060ec855315d5190e0ec8553041a2bac3628642800f00b400d81e88003001c000800d13491cf607186da8e77162c154473381d202aa36dcefd0db51cbe02c81188e5b0d1c596471d8946112238dc719092212744214719892a211a383c347068a22520a4c1b904d207c2073c0e71335044e02680f50292044a08dc19902351bee2c686fd0dab13a40194611839618421b8cdb3040e0dc233ac4eb0772150a336c01f02211976113824e8c7f154427943cf89320f3a08fc5511cd5022626b85a50dde1b1431f85bd09e5017e2848eaa807301ac036811f0072022402f838d1aca01a46b58207020a054c0a0871c80bf01ac0348c1d0712306402f817917bd1946253844c8c931244212843a8c4b04145d4460b87b217322f3c1830c15158e0f1850483133d843288b4c82733a7c1bd411f823e022409c813700720e2c1c6810500d601a40a9818917521cbc3998425092210ec34c86ab02e6121a194c17902e632aa08fc11f0272022409b810500d601a43a381530e79) (ReplayFast.packedGroup 6 0x26ee2d789ba811316440444ba780ca3c524d8c091174d1f660c289b08dc3018c3ec405f8a121b8402f4fbf8c7a17fc03b800503e53be60468ef89d3f164474f4add8b262b727dec4930bd9130626085de9f770bec17c80d69f7301440424fb78a8a183428b4fb59852360c6d08d891aaa08146724fb3812602641f34fb1825e1a2a7d7c12f08ba3eb67b1845a9f5704bc1544c19907230623e5c58b054d1cde173891a8e571cdc23784730e551cde39b84750f953ea619588389f4f0ea4057436789c60d9a7d2cf4309913e8e4b3864912e51abe3578c1a9f43078c0e18ec69dc3084c1204cdf99be3b8460040a9896a02a41df49bb8b6a16c44dd4f9f8ad63af24e4c5550a9e27227cec095012e3a927c7c0991f1d380e0cf82d49b7736ec7018cc3047a37126ddcdbb046e08fc65f4dbb996208e46dd4f9b85ce0b123f6c4b5015e1fb423e4f99854a3cc415b4f43817e3d0a054c869015208e42594f97838a08c2454c0c111513e560cb86ce94a300b45284f8f865a00ca7c6c32d1f170fdc1dd4f8987760ffc22f4f8389562fb21b3c01d00620d9a78dcf831e36302a7c1c135028230727c0c24f1eff0c5c7bdc27104653de677988c88fdb16e40f687ec9eef174c057433986720eea7bac12d1d8e0a9c7b9c27304013db61878d949ec710041c24db381220fbc6d94dbd907216324f7c9ef186236f46d74f45818202fc1854f2b852a1172779c92b0426265241cc2891071282e03680cd1ec527be5058f6c90730a2c019474f87f6108201cc0390e9d20d641c883508e627ba41cc46d08ca20e2001c0650005345e15b80b693fb27f47958f4514792c7e1738ebd1de60b1a52ecd171279282e1048203187927fe217828b0b19273650589ff139927460968aa508be10b41c249c385ce2c7c16349bf937e27144e8846313b526fe4df846908ca270a505ca0b149a118c52e49ff88d211944ff4f7185ce0b0a7b6cddf1b7a313a000c06700013d9e07c80fb0b193d8e03580cb06160aaa5cfc4bf144304c423049f18b4a3b5c797485590aa11ac4fd48df94422e7a400c8df08d211b440048df91be11d4401484d909a11a4236883a909b27c423a884c9ebf0d147244f39884a124479c4b278816107c5934bcf868e2f3a79ccf390dfd3d4e7a98244946f28dc2488493142d28de51b849d143d39e63a08f5317b12f3e1a289e8882b0d0c5e7430386061782201c4150806035a29cc5391cf2122278fc5b109263c7a36ac58d09cf139c36a41eb80ba07aa7abc575090d00fe37786ed0d5a398401f8486965313642a58b288e1b166c3864eef80ba1d62338c6550ce1244e2a9854b1225131626285de8313096c0c447058e0a1b0a775c2871dd61d5a2eecf571dde17727adc27704813d662b4841a9eaf136429d4f5585663a2a724c5b11c913d4e32c86cc9ea307643fa4f4f88c60d143244f4d868a3d2a5c1c61909b22e0a7a5c6af1e653a361a2894291db118c74648eb91d623b2674c59119d11cb62d885931d261cb27a4c45b08ba1004264411780a6045a7a2c47113e53d0e06984209e8311ac4a44cc1885a3302589c58f16253cf61ff83a89e7710b42c64f398d56121a357c6af0d3a192250ec5b30b62287279bc29705a53cd630e87110bad3c8630e87110bb928561578ab891eb3acc2d148e791ce15542a688f491cf28542a788e69ae735cc79088c69e67109420d4f31825a0ab2732c2ef0ead2dfe2128e6496d3165c5bf4a25884a2da2474ca250a9a153c4744a25944a155448149fd93fa3caa51fc46508d211b441c49fd88ce11ac4fe49cd947e11bc4fa49bf937e2732797c59d13253cb613b8310953f2a7c4a8898308c625ba54fcf2d153e11bc4a24f2d929211a44b349bf88de26fa795c85d107a118c427472980721ca2793c5b30b6225da790c55512bd315e62b83e69e3f1bfc3558e649e3b0a1c18082d49e130a1c18082d29e070cb41e04efd884e1162012c0251cdd3bd62d7859b0aa22ed26bac5bb1ae93bb6274858c9dd718441694edb8b0e3b6a774c58f17813b8e24d849512e53b7e2cc84a71cc53b6e0fe851694ef163c53b4d2b8b1e16c46954ecf8b120b4a6bac287122d34a602d8368945f166c2ce8a2e9623126c4c1402596220092688c4a10936289a4e3c49b0942271a554c49b09422562389c4a112b51b6602e805908990f4e25686af0e26225401fcec302ba2aa2012c3d312da00fc292803f0a3e0f4c36c8965092a0fdc4b4896b004a16441d38d1112e11b6601f8525007e0f4c36c4b9f9472124c50c46d98a3e177c1d3852b12e225a44aa8d2912d625146ba83430db108b65cf822c9d9b153c30e4ec581a605aa51ac495093628d2755c54d1d5533fe7598a96965f0a1c16c4b1d8a962cbc713403f9a86177c1e9896512ce123c1d38971095a2c74762803f117a153c67f4ec5874e25542a68cff8a323aac4b54b1d87a6259c4b28971095a25bc2cd848f169a16c41d389690a96176c58e861f05c60844143869719fe0b62755cd751dde353274fc5530c393a361a28e27178f2f1c3654b978b9605ac7524025804a02642f18303060a2e5a73fc2f10bc50f4e2ef83d29c933a4c7134b9f89c62e7a6d2c463068a10ea6a1c3f71a852886248849d1441359602e836a9a9b155c2cf85d69a8f0d1c56d4b2983b239aa1e9cb291cfe))) (q (q (ReplayFast.packedGroup 6 0x6746468c81192e09b42ea808d01c21852006cc990a2632441f9800d17b900461048c88801b324464c850702fe0494311868706f20dec039800d00222c0c31ec26d203a323218ec6230d0e0de20fbc147192904e60bf826d07e6049e3708af1011e0034643837b0a0e2282007c27301d6060c47f8083191e007418f82010a0e04e4092400b831e018c0058f471e4a3dbc00781f6801700240058126854732641f983ef1922324c7548eac814b31fc1518c8c80bf03ac02f80a5192218f418e85070d0b403c73d463d8c7a3a74092431d9d62068464140a580be03ac135850907e61a145a18a3f06f6324c647831d07ee0f5c02880a48d0b1a0c3428e9d0e7e3d9400781f280bf0e1c1cd83a11922323c18f83f3147e017c341800f0e1540b61d280eb0342320c815c203191140a61ce851315e60e12813c18504be1a9a812cc8105721b3a57cc6fd15f1408e645829b18fd40861308c9882ef05dc061839d0062144c1c2501f8536322a80ec2971915406e1018207190617bc5ee501987ae3c0a80bcc7f163621da80acbdd20270e3464a5011840e3222650cca1010d403e00f87f6994305346454a3f8a120c7c1f9837a93fb131406b484993fa20d641a8a3f08ea11bc42448f18aa615444784bb988da11cc51d49cf99422ee24d5c9cf05ce26aa16bc2dd05ad24164018904a01b15044284f9d90720a9a78fc13108b53c3e3fe810b11792b965728b949dcb013408c421d8b2e0872665c01f07092b8659d803f15c1329e1fa86a696cf036c5b34c4780b60462616c05302312b9601f8ae497d32a8401f8a7897cf0adc1534be380ae14e25f0cb030dc200441b942d785ae065c1694bcb83323b9a5c4c14517c12dee02880829427127c2508a128fbf153478f47bf86521efa3e9c027003204423e8c7df0fa6123c3e847df892612643ef4acb85b63e72561c59119950f5604e83d482c30fac5e5415f82be05847724735850e3e7204ac097012a0a1c16b423d994e1cd211ccac304722f8c11b8be8847308e411e8c2e958f026404b854895872f9c616823f188d2aee2d8854d0942187255bc5b70b992ace26f8a7e955f025c04c888c937f0d8c5bd47c389361872335c3471c4d18262ce881a886f1824335408992de0d1c4b0403f807e041404483a3825a054a165c98b110e076446442bd910625f40ec88c0850301743e1836a835b172418b4089807e022421c857d035a0e741d18f0f171d06b621c864111fe05e45654089874a0af421b803f0c8202240a68179158d022632085970b2a14b42be845d08b6144c1c1808902f22aba044c641011201a42e485950b320b2c3108661156606b40d78179033226fc55d831701d62e245618b0b050110de2f783a5086d267e2cb804f03d207140f285c9133d1a9677d86a4933f190412944378c8205e455b42bd8b8e03ac26983a50c82020c00d8847156500fe0a1803e811316644b3403f807e165440f403f8b2e15fc2e485950b32204c4cf8819102e10e4219843708d21bcc40788212016166c25588150a42206c76b8bed01121bbc01f86ad10160af4243500b8afa0e6422c40f181e208aa804c22715dd2e26135825d1711401e12e81f28143028412b500587c2293a801c4bf09a539262a58e488a7b16542cc8a9e8a73165c2cc87008003038c00043c38a720eac29e8571078514e62a683ab092614e256dc0f7108d2a4656d8a90853b163414e85168f6b00743da500180a602b27f3cfe7157d306660c8032898f131c2f14fff87fe26ca701c1991c053ff62e2824f0fd93fee03080e304b60bb278bc1c313a9268e2138827825a11720d8c4ad1e2d062e15f83ef0a6e062c4d181b1104d3fe67bb832d015d1b962138abf0dca111a7fbc42715491c16248842509b20d1c31f83ab0e093fd65d484a31fcf016c2234f598b26204a754c4e50a8935c611f80df1d5132860bc8ca08db70fcc36d45d7895a39843558f590bad35ae2c9849f0c392ace0b98179156532960b98179194932ce0ba8cf6994305cc650428184fe0a0411b82031965357e01d8fe6982f305c0a3813b1ae1305660a8147027635aa60acff51829304660881471abd3fd609e8c54982330dc09e8c109fe7081c7df4ff1805a04427f7c02b06d13fb60e389d48dcb03d402d86e48c1f2d3c3074feb89ba3a0a7f4c1cd1f693f9e1048076876b02cc1da4fe5806e01e273ec01b005e0da23a1c1830e863d924eec19d1cf90c9e0068013064d20c67f289dd035220c27f2c1af034e217a7f1c12d02b13f862ef8fdf87fe0eea479c58b08b5200e479880508ca200a482c8f7120a119c40348f388e611b44794fdd87ee150a7edc2f506313f66217845c9ec3125430e464f8b1e128461c42bb857606fc3278f609783163c2508bc0970716445c1473d84ba1cf27ebcd130a863f56530855114610056190804900292d960308b649fa7144c7404fd187e23ad20b6c0eb00d2067c0b6422f812e09bc06b422b87d60c8c1b941d3845e08ac0e985429f9f03f44234fcd81d20fdc1ed80a7003e0eea7e5c4df0a89357e09d8d5e9f93038c03d434b8cf60d2a7e3c4e514fd3f1624c861c9f870e9c2a140cf819e032c2648b189f8330f42848c5c960b2c1403d44b7896e0bb2767ca7f044e3b3a165c13505953c562db8ba0946b127c51a4e278a96389a32ec2dd0cb9) (ReplayFast.packedGroup 6 0x322409d886d1abd002600580c10c7601cc64840038012000c80e8c84800700440288bdd16360bb40088c7f001a060c644801118fe01440018bdc801b004463f800b01b201445ee80b110ed00266468c89002602346408009002231fc0c7805117ba048c006813b1eca188410f805e8027004463f818f001603640288bdd00c23d1c794801118fe002c06c805117ba0184091800d19121b8c81287d880233254644901f190a09740288bdd040e002c06c8013002229a431881470a0e3efa009c05117ba322480f8c85027218bc008c0111922115c64b8c95191201445ee800b01b2051c0c384cd036a322c187829919190046644901f190a09740288bdd040e00442fc8efb1e0e00ec1bd81f300260dda01dc051202900460288bdd1912407c64282070016036405e80bb02462ab4555803b192e114c64a838d002201ec641803d0546071c57c8c8e807709740288bdd040e0fc40c3800b01b20c9a005c0a51922003400581230076325c0c6816b190100ee22b8b168017002c649809103ee322401d8c8504ba03940058c93012201445ee819b014a32441fc82070242141c5348c9483ef066c644803b190a09740288bdd040e039436f400b814a32440fb80a51922141c1bf81fb191a0294648819b1912039401d8c8504ba002c63f845506660fe45568aab0dba0a8e14a8c8a83f7029464883f900de01445ee8c8900763214103800d1616321c1cc8adf0a0e0ba43a58c8f1e0e00f42fc8b4106e9066e0528c91033632641f78c9303ef0e6456f419b801a0294648806f07d2322401d8c8504ba03940288bdd040e066c58482a31919066e0528c9108ae0de464b40a580a22f748098c890076321412e805117ba081c07286db193100ee01d8c99191201445ee80a50336322c1cc839f1922325464782eb03ed066e1378c8704e632340cd81fb0cb60eb20fdc08f01ca01445ee8061204d066e64c83f307323242052caad15560294648851311b60cdc79d8293191502960288bdd014a326464481f71915029601d8c9907e609bc64480e500a22f74283851103f6066c64982e9191e00f418f838b014a26d2174cea92031066e64c8c8700a22f741d385370a92029444e838b191e2bf46418251046e21d2052c05117ba08246418c8b15fa323c1758c94807701b464480e500a22f74030800d1e46324c04880a5192200ec1f583230412320c6458c99168e0a5c14d82610a0e323463f818f0be10296036800d07f2035c0158513033500ee036800d074e00ec64b83fb045e035c6438c990a6e151c3ae403b80a22f7480983eb01223224072805117ba326413080a5119e2d94283803b168e320a15cc03b01e303c403d419580de035c015838483230734100417f81062bcc665412784c23d1a02fc2b90d9d01466448051193206441d280eb02fe020c00f902900bd014681080e519320e940c88c7f01d605fc0ca8c9707ea060c64887f700a21b846478a3f024e32120c8c3a501d63282052c1910326029215cc2b905d12d061c78c94802300ec06c801100f504e612e8f5d1ede04e2584cc7f031e405a0fbc3f3192a0984072838d03ee321c0478b09190a406c36d4b09992a0e3414b8c8d053631fc58d818f17c107de13080e503ee228480d8c8494d30e341c78c911d06323a02fc05f19091c2e26f850483ef0e3436d81f6864f0c9c1bdc50919310c9e534832706f5048e09781231fb10a8e58582a283370fe4385412387f2006c1cc812315ee2f72091cc8901ca00bc1cc83850a0e04bc0bb8b1b02463a747f9819a8273081c1ba800503e1048e0978c7f01da2c6c091412182422d94283803d02711c2e1cc83848c7b14542c6417782ee18f464c462385123b6c7764375840e3f22175c2eb190a0bb680d8c8885d700f418f83f30712141c1ba86870c063224071807905362c6a134c0e1028e01e20fbc8a11909065664a8c8911fe03ac0ca8c91191e0c7c1c48c8b204203943118c7f030601cc3708372832b403c7b181950337144c642419588ae326402fcc7f030640b402f414984d2002a09cce81191d00360068c8519120974072813917ba0e9405f814902ff04cc043414983ee325c1bc817f011a00246408195032e31fc0a4819a83ef07dc0ce8c7e83ef0664640819f191a003464282eb02933b44646800d190a04e45ee85ef190640ac0a4417f82722f741d2800d190a01940bf82ed1d3a1c2c0fb8c7e8e1702fc6504623829a021a0fbc00d190a066c5848197174e32320cdc17f1ec904e609c8c8d0336065c63f8b0903ee3a7435c41f7827232340cf8c97032e03841bc8c81011a0034642806502fe07dc176437987ea32620fbc00d02ef321412e8c888273322409c8c7f01c20654640808d033a325c0068c85040e0034642826900ca05fc1d68c99194e196a09cc1f7001a3214808800d190a05fc67280e3191101f65a78232801f038c6af400da03e003463f8139193231fc03e800f192101f606881770a260802006cc7f001a05fc0688bdd03ee038464a8b411d3a17fc03e8077071a00ec648863b19050036811837917ba07dc006437986f2144c64c8c91001e04e609e8c94801f0fcc1d2800f191a04e40728c8886f302fc0688201003a3a3a039c3f3193100360688bdd001a2d1c0088c82801b2f74030817f0a0e144c64c8c9107e6003463f819b032a)) (q (ReplayFast.packedGroup 6 0x181c317809f036a0f2458d880a820f01145d48f0d020d042621389170a1e1172083cba91312044407a80ed004e336c2e585c90b8a134c25f8e77036e26040838e831ece1374463840304b202340ba8181193a335466b8bf30c9a0fbc0708b02820f2ea44c4811101ea1f22022c2dd046a04545a184bf09763b9c0c5806b08ae011467e8d49011a019c3df8fcd049609344c081811a96348c6838d2f1a8a0fac191825b03760124072815f0311011616e8ee7079a01ec0b28da700ce0b741e6807b02ca1e34773811505be1efc7e6824b049a03a406b82591b5236546c78d8301ca01140dd81090346041c0b0410980ce203440981a50212058203dc07b1029062e16e8b43097e3b9c08a8b510b9e0b7c0c5830b04b21efc7e68bdd19fa339c6978d4f1a9602340c080f301ca0fbc792418b968612fc25d818a879b2e0c405418b85ba3b9c08a82df0f7e024c7e6824b049a03a41e680d704b2151c5ee8cfd1a7e339c6a78d071a96348c03181bb03152f760b98ba79aaa36a46ca8dab026a36ca1e6c11500d201b473483cc9707042c48f4b5185be2d0c25e8b5112812d962878e80850b109c22d421b85ce16bc3328d6b1f360b1c142821a96a3069c4104a8b8fce059434c86950cc61bdc54582c49687172c2694b41903e042c4b74a6996a229a2592c1cd1e612c6e17385af0dfe176c58bc6630ad63e6a586c2e71f3e3e6a584ca9504a1027e06e809e94db17242e28a6c8d03164c1a0846315ba05e43404b018b120a9a10dc53304352bf66c58d971aae1adc6154af381be05a2573c93f155b06bc4c14aab92fa06bc49c4a918b92171431e82ac935726ac5214a6d8c7a0aa24ecc54b03f91d763ae81ce90b7293c128482d905a27640d3885a8e1b0b9c3864a69924624dc789898480fb15fc2c2858b00f928fe07f816e947304340878032910b1544442450d8b3e143224bc4971b4928962a78ee0936b16ec7fe4997811e3fea054cf010151265606d8fe4845f01b4117498f855e3f6a4c4c4271fe9260607490048bbb152c2ee48ed892e23b2396c5510e5925de17c85e084f30fcc13c47ed8b761fb24b6c2df04ad257e2488a24929f0a24776493d8946134a494c58f12f10e561ca87bc91a3016475f48cf829e396a30ac1930baa1852463c32b1dfd20b60d481af1059226e24c834708ca2a4240ec32d039d1c1e075808683fb07f449e8707180907f63a8899703fa262429289950e0e2604293894f08de20744688cfe83fb1d440fe889b129e14ac4ca8707130211944b685ab12be15442c8881d134a18743778ed7132d07f63a88707130207f44ca881d134a265c2cd85a30dde3a7c46388cf11a312b44bb41fd83fa1c1c0d48980919f32ec3868996914719b412b489b8e0e2604237847103fa265240ec707093626020fec2b5103907560fe81d4912f3c7414383011889221624e8d4690ef0dfc77e48658b1e30e2383c6f3134a104c4af8419129e128438389950a4a147c4c4898f0fb3164426b85511d26328a383c7d90e0e134a3ecc419129e1c1c25184a512da257c4bb84690682192434a86f70bbe21da3a5c59915cd1c1e4bb841312be10644a7886512da0d043ec874b132a192434a86f70e0d21de54b899690db0c1c2f048658b32134425e84bf1752109c4cb8447067e1d2c4ca841312be25dc2498f270fb213442c784ab001a11e44638a87125205945928d950b5a3a84187893c8fb310644a7841312be13443a589950b1e12ac234896d097a12fc5d484270b323c9c4bb8997001a111c249833f08f2231c543892902ca21942d68ea105ce24f23a5c4bb1d16147c3a5896d0946109c4668e810ebb1b9422e474b8a4a2624442852b129e25dc2128491068a3d5440e807508d610ec34f867f07251c1e54b84bd132d1bee16f83148dc7072427f89d48dc323fc0a946df840635c232bc54b0aa62362286c4db0aae1432122c09d0942195c12246db894e111a367c08f11a11b26528872e854f0a9c154827303211a9626b8d68865b109c55f844700b60da4198832d0656117414c8295015e245a33ac2ef050e2ae2090c12d0be6048441c8fa0824f0b8c093466f89aa1512336c1e51f2607a232dc3af0a91194624c84ce8c9b04ec09e8bf28c7702942778eb90cdd17c62a58f5e8b5b3b0c38886650d5a3d5c16240b187fe02c21e6cd2f19ce302c35b8d1480130fbc00443ad875a0f344514563929613d64a1834712890f3644b83ad0682226a1d6c707112d0dee4b5810b10350de61f884cd06e61a9423b40f1871603c20b0c09102c10dde030820704ba3c621bac1bd0c9a1b22193c5ed0ada13ca176c0fb14d90bae25d83f908bd0ba60298842854b014c05342a38a9a0d0c26c83cd1945090e01886750461087e027808483f73d4c27a41f7894e2efa0f9c54b1705066e2dc85cc831b0d7c32841778ada39aa09cc5b7084e2afc4d18447021e04341c088390df5049e10882c2816b1bcc05a41238b96400a090c059009e055a05ec46915c628e205ac59b12f502c619685ac814b00bc336407b82162592039c4271601017e2aa856280a3155404e84a1048500ee1138548802716cc2c98f3880231624152400d81ee05aa005c0e5024d00261908b0c800705dc0018009190a004463f805117ba1adc6444009816a004463f800b01b201445ee80091906) (ReplayFast.packedGroup 6 0x1172063c8db0d0a0a140a9409f8b9610642698f550b1610bc04f404b8ac61f2422f845d0b1610bc20c804b1eaa027e1e683750a59012e2b1845d0b160b7c16e845f097e12f404f804b055a2a5425d841301de1f8c3e48115018e33c46808cd919da33e46778cfb030609e2063c56308be12fc25e82df05ba11742c5809f00960ab425d868b082603bc54a85490832107c3f187c906f63e140438afd0aae097a04fc45d0f96027c185404b802a158c22f84bf0976117425e841f045e01b420c84130fc610b4217868b0f92012408482970c42031c025852d06ca16847aa8087022a18bc0e082e704bd07066ce8c251aa2367c21c838d038118be67a830f19e118860368a71168e186e04982508ac7186c16e80150c0e12fc77384bd09560fe4024810905be17242e284130832065446d801f066a210c7418cdb0832236c14284130d0a054c5b782b70522149413a82110ac60dec3108b89201918862cf8b1e8ac733dc5fc838f0ac5186e16e8607097e3b9c1fc84131d0610640c58cdb11b60a4c00f828510862dba0cac41f08320652303c45b083210b446d45f791fe3f8a2a0c16512f1103600c8027018e04641858b70880f0b7416f8b0886eb12ec0c5868b06ea14142f78152879b311c3704331897a20844b8846d1331097e2a0897082c7059403d404985ba17142e485cb002a01247aa816304be14ac405891f08d6246a12fcf551d16109c4c48ba919b61f54372845b0eba02941cb84bb10721b720fcc115131204420c5c5c90b8a11441cc83350db9058e16e877c80930b743be82dd1256012409682df05ba00540918b43097a058c25d85c90b8a07e40a986e101d6035c12f818b0662162434584dd1d950cc616e818b0a0a03ac20c81a084bf03ac096822104be15247e680ef04a210340d0425f825a17242e285890d16139476541f980920b7c16e801502462d0c25e8163097617242e281f904be262466d89a302be1394741425f85ba00545a184bd00920b7c0918163097607e4142812d04be1a2c2728385081a101c7c582210a8d097e25d854317e2100c07741f9825a0b742e485c5031607e412f8419050a0dd41c284dd13fe0cc21bac45d0d1610bc198c72f0a090a16017801f0231097e623842f13fe3fac22e41f99312336c0868a8d02bd062e496818b124207f424a8d2a831726bc4db849510ca153420989a680930b7c15b804882c71f543d687b7019a11b4393404b83f209bc01981e110b61412024c5cb2006062c16e82df0b9617242e284d3097a282c024842713122ea466d80a50222057c41c80f51f6229b415340498316005416e8ee7021204541e68cf300963004030808d05ba0f3408a81ab034e05d44118829104a000c23481631f9a092c12689811a6e346c6818d251a6a0c840dd804904122c12025c11505ba3b9c1e68cf310e6012c0c7c1750005062e16e82df0b921714091818b008b063c14581a28043005c01080690089068e09681551dca3f8a0c7cab91d8e09cc379830a831704b421389891752336c3ea810d02be139c580415f93fe245c088815f107106261088ea882f73d8c345410985be17142e481090f061dfc66d8ba9131205ec0c489ff022106263c1877f1312268c7d4891682f7336c5d48989066205ec07a8419151a39b20bdccdb084e116c345816189762d920afc32b1345046e2a6864e8213005416f81091266046c49f846d1019046e406846b0a5624ba084c2df12663d5416f8015083224bc234893e81e7059424a85ac81df3a2419c845c819b04b4036806f019a1174185858b1e61027e22e87cb04e61cea038c05d0a061c3a022c11902ad005616e804502463b9c00a812d1aaa365409984cb05be08d46cd809f00e203bc61480e301e6063c0928f110c4103ce6cd8da1052e3624103887881df04cc0a78cfd01ca03bc3a1409f84be09746d082971b1101c616e804502463b9c00a812d00e230a40a78cfd02f232ac7e68ba680e30b7402281231dce00540968d551b2a01c46d082970d6e3622038c2dd02463b9c7b6801582ea00546648045013e0054079815902b604a46164015899601140ba801502660604070812d00e2327430b86211e523a7439f862f0bfe06d4661800f061e32c46668247052e32fc65c82070bed01c6022801500e204b40a9841305d10056022817502e60052079c0e7081a190200ac1330212185c74e801501e6053c5f9824b049a31340dd8c3681e7000c125824d1a4606ec6834015821203cc031808d002a053c08d401597e63f34126898118f230dc00a8c6a823702340ae87bf1f9a09344c08d4b1a0e00546a241098212052c0a78c1c8213339c0a68c0a820f3abc623409f808a0b742e58235175224f466d811b1302027c3728b5e813f336c49e8ba90236027c0a78d9b19b62ea449e809f029e26045ae409f930217242e2809f020e268a06dc0db1725041e213806f1d060cac084815902660a440af8a39039a2d3c083415f812e0a4c083c175193a333465f83751971027e0ac89810236109c0998d551956060c06e89a31d060cac037809f0522041c014829319c63ed2083c10d026617242e28a3911a23fa204fc5c50211011626582dd046a2d4402289891752336c08880ed01ea03dc0838b211aaa0a1473b81b7130212ac6d48c29195604ec07080370d7205ec0c1861b1e52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10940b285b502663b8c2d0858f067e10fc34c86a30d2a1aac315861f14d6121c0be83c90956057c0ca816f19fa2a7c2348b6707422fe20cac42f0252116a0afcc47085e051607a845a824f0004079897302ca1e6c3cb81231dc6172c2e485c5084e2afc0868447021e049c0a286ef02be1e6c3cb84e702c7342c4bf41458cca1ab4162857517162a92093c79b0f2e0512079c2df02c6048c16f804502ca06bc09380f3126611943f38ebb1e6503ce16f80450246049c0d787830efe172c2e485c5084e2afc22380f3028b0b8c08784271346057c1958589164a28e2079c5cb02460b7c3c1877f0b9203cc4a0813916b1049e0d784ab099a12b44a085e305c62a2c7fb89328247000416f8123017b02f440b412380020b7c0d481a7126d040623287e6813f0b9c0794045824e000416f8045013e06a405e404585ba011408080010b42049c54f8105025a054c3208328820305bc080802f024501160a28001024e011404f82df126606cc40941458002049c022809f05be042c05ec1af1019027e4b3810b102d011609380011dc60b7c04f858f046a02f40a280450316259c219843902ca0654685897f0a3a0dfc4be85e50b4a3924255856b03fa121c33380c6832b1bbc3568b9a831711940c7414592e611944b24045828a1194499897105ce0114079414592ce24dc3cc8795130a059417380f3095612c425785e506fe25fc3608ed70abe1bbc0d587fb043502f6096812705be000404f82dd017a259c49b897302ca05144c282e70e1a2a5c2bc84ab0dde2a9433286ad085e2b64535816f04ce0e9c5d340bd85be062c0b182df013e049c05e81af12820594539895e817b259449980bd12e1062e09382df031605140c7c1af1265062e16f8163835e24d20a2c12d00023b8c04f8165084a16d477485a90dde1994356848714d612ac1d385e31d220b8c16382110a6a15240fe4127820a172c55f4123947e3b9c61d80d3033228840cb8a910709042641c803309da245a078c58f1c91033600c8fee81970b3424b40c78bc2049c75440bd895a1c3204fc2dd05be2464000804b835e248a024c3570e1501164b384ad12c900561d3854680030b7416f80010a3e1bcc00a80cb1416033415b40158002147c0228b4d0092042400a82e70de6106420f8413081616d404f80bd01e2031c0968aa501de1174255815301ce068428c804a818f147c16f85cb018e134c06b84ab03fe146404382b706ca2fb45a08d351a4a34346008207075903c625f8f1e818f0b7416f80c5081902f62058001083e172c09180bd0052025c00c80930a3207a412840bd8b0e035c0ff851708a2134a04fc045002a0004379841f0826102c08282e9028a048c04f858b085e04643978019080e035c0ff82ac813f0004209840b008a0a141dd8519022a048c20f801505d204140a2851f169a012408482e70de616d42e485c5129e2a9422e84ab13aa012e2038a910a1e09441418bed042228dc7eb8b52808b0054000841f082626245d48cdb108604140a287c9006b1464463401580021064209801513122ea466d851906d2231c4d180a4802b1bcc2e584d3002a000428f84190096104c20582dd05be12fc1988195019a011407789b314e200d40ff829103161d4a025c7cf0fba11a43f9403589561064209851f14e207fc15682750b160a2c1088519079a012c01a8a4d14ce28cc52b8a6507560db2025c9f513f6280c4f58705141100d646f8469017a28645218a4b07560a8a000c41f000204b409781f91752172c00a813109a6115c25d84ab05ba2454035804902121064209804b032a063c0498fcd04960934040884301ae00d40db809f1682058c17381430e3616b440a409f813e031c67b8cf917f233c467d8ceb0356082407841b79d160a6c14c8274832b172c20c8015025a04bc0fc8ba909a612f416e8915009204240ca83311d160a6431781b702ca21520dbcba912e10656096812f03f22ea4160418f800204b409781f91752172c26984ab00920424173814506f6167c75e87110cca1ab40b1807b092a3d5c7cd41458092042409685cb00960054209841909a612ac16e8915046a021c096812f03f2000c1738ba9028a3a2c14c88a6828b2d3404f871b018e33dc58d8bf9071e0f2c5b3409f85ce051c60182991801012e00a85cb08261064096812f03f22ea4269845305ba2454024810906ca06dc292804b052a0a7c19882e71b3234cc62c8145018d012e1b285c90b8a13f42c64001809612ec0008cdb1d021f22025c60708bd000616e82df0b962db426982eb097e107c0008195061611742c582ad045e1882000c01505d6172c20980ef083e134c25f841916da027c08a804b00920b7416f8001031e11742c582ad152a058c0638147010e30245fe8181180e2ffc5fd82791819063e209841911b6007c421811502c6063a0e0c147028604f45fb400184b2005417585cb082603bc20f84d3097e106404f804b0092042416f822f04e6021c2a38001182e031e0b288148003172c20c841f010e134c25f82eb045e104c07784ab022a0a4c15b818b0a4a117421181c10582031c17282bf17fa348468f8d19028e0002160c5cb16da097a0e0c11505ce031c1bd8f851ce2167c26d85571a9a17742c882c10e21031e6708d3d180634ec693813d030200061f5838d0001027e20c80c7013e) (ReplayFast.packedGroup 6 0x216645085448557067c7a4412b855e0bd409582aa90af15340fe4855834e06bc42c484b9a62094a41cc3631053178c48b4823884e1122404c4e102f51fee20b840501ad1f7e2a683ab1b0d1f7675c89fe8fab215c232884a8f9f15447e247cb894228420e9c1d30a8d1f1e0aa8159009a2bda184c2df11450c1e1848307081111262cc858d0b8611223e2c1530532056a3dbc1650fbd1ec62cc842b0c5d1026204841d01ad1eb602982568f4b0bf417f80d68853129c2148449088e0d3c35c4429894e10a421586b906be113a160c24f0582094a3cfce5903f91e5e09781108f1f11b4234880e8ac711a42b1478d8b36123c25688f48f1326241b48cda8f0b067c06b41098b720422122c55504891dfe2d788088efb16bc2d88a628ef30bd406b475f86fe268a3aec2dd1d9d1d4e24f84a113c51d3619f8cda8e870b7c0cd473f9f06134a11dc71b12a506ae11d81ab0d9d1cee10883248c7f127c24a89ec85f7017456442f98bc20be417d84170c7d1ca65a782308e4f30ec15647238b222e1a18ec31d125d01a603485e08e371d4436e471189362ed2386c4130e190c0e000829480d30c0c034470f884e1a8a386c49509422792382c49b12911b960e38bf4874313141d046dd925e1bcc18ec1af1291005e00b831c8617005c185409b802e026a084c01702111b5600b88d08d73005c51c4121802e048232dc0170cb504e600b813885db005c17646a3802e1b521d0c01707411a6600b8f228ccf005c57c464d802e3e7231fc01713f918be00b8dbc8c53005c546428f802e0a3a310c0171f1d100e00b84028c0f005c59345e3802e20e22eec0171615035e00b80d68067005c019442b802e10aa2d6c22700d2177a1d9c3b31139158e248849d13c914d60eb8ce888cf12741a384670ace15a45e3863e819f11b406744c78002066a260c23304e2178221fc9b30a590dd635e83750d990ebe00b8a70860709c42db81d300de183a034c54700d2151210ec0170bbe17840cf85b709ca26cc7548fff1d1201bc1dd8b0b0a2e3edc14e801f043a17245c64163868e127472440cf910a2ef2037c3290bbd01b61b18e990899008e2d7802312a501ae4f98bcf140100e62c68017075d008e2d9802313ee00e40d789c08047008c18184c1002e16cc3e380230bc20c14537406989d63f7a01ccedd004716d448d4017802e1e12010c2031511005e58c8419002e1d443a64017802e008401c8069004630dc2b18c548047008c01c8207087d008e010803900da36dc2b18de2802f008c3c2801702c607a2010c785019e01bc010806b00d2008c29a84c7038114d6067803900da01ac0348c15028e04f460882031825131e4ea8529056d10fe067803900da10fc09f8dc5040a378a21fc06d00d6356c1028d60819f033c037852b0e51058e29480cf80de0adc0104039819e1d7c2958038819f00842d082b700df008415987a5098e342c377869b00de01b4035845f134610fc255858b055a0b8c29a8797019e3b4c3bc87890f1e058c0b98100898f131c3cf456380da01a41048203188514d620c878489cf2c740fe44cd8a9a2ed2263c5210f09125e2d98fbc88cf154444d44638aa2135c6a9443f80de01ac22e4021887e00843e2806b00d20562010c43f0e4610c40358020887f01ac0348c168837106c6e5443398a2343c62a441b8a123732206c49516e9101e2728516879b082462143cb84e201f21e4c8a10ead0eb618484c687433eec2f0439d809a020a1bac65914490db61fe83388663000412b42e585ca38841338e0085cb096c1308e0e824b0b94092432d81160244654432987fe0ce2169c2dd05a50c7679d8c18861728e422542e587e60c72166c04f03d103ee07d872e8347147c0d142c58e5e311c28242c180aa07a215fc5af0b6a26f2151c1810306303a112c2250a8905fe1ce90290a2600c40bf80c104010a562cc87b082f705ec748428590ca260a13cc88904b3076446542518b5e1f62126c08f04b63d1a0fdc55304ee07640fd424b849628ac2aa890a8497154c2a888ee845f244c485854f14c1086e26b8ca283ff12ac739404b809607fc7a089668097203c40b8463102501162d985b51241000616f82dd008a0654000804b05be0b740228195000205940d78972834714ac29281a2832b24d40b28918808b011400082df032a12ac0fc821b126a12b42ef8940843706bc0fc41ff88e2119c4a241b788d6259a0cac045032a000416f85cb036e07e649b81a71eaa205a0dbc52b0a4a068c55581af126a24bc49984631e99068e21388cd0eba073c372832d069e3eb20d0c5911c910116000804505be2b9a0ccc073153d0656022851f05be24fc0008aac82c7199435682c50aea106a009c42502ca16d400984cd1531057e1d389b281e7109c0794127865613141c240f3888e268c0798ff6824704b40aa81a3005a10bc07c82171ee903ce1958f628137109c55f89a314720cac223404580020b7416f8045124606bc48c404580023b8c2d080450b1e16d4079897302ca049c4b384250136189c34c86ff02fa1f9c21f8a9f0796103c4ac409b846a172c16e8001008a048c079812702be25cc4b3842502ca3b8c2c786ab14d6121c1d384ab02c61bbc3148b7502fa026c1e483e712b1058e0ca81630bc906562d08a9f152e177c4c2416386fe058a0afc97312ce)) (q (ReplayFast.packedGroup 6 0x55c2e583170635074626e81d10a090c5e213851902ae172c18b82f505323d2222ac5bb050e0b6c22a8a370c6918fe0f68b59008209fc5d4898919b606ec088802703a11846474846f11b901063088b590082096e16f825a8c470b7c5c4461196b2000c47381ed107e219431f875283db0abc0f645bd9ece0b1222ac2db05de3baa10ccd7313f5075615786748007146400141d19f7213742cb8f030fda1ec40e881d483db04b43e341d5851207520e8c1ed0c2208c439481d10c461154156400396b2000c0eecb9305be095c2de89811521000e00181dd04320c6c2e58156843307740018219131e000c42884a301e5086617b821901e52146213812d1e9118d614382ef1212214439341dd8ea22d640ee827f137635cc5548ee882af109c55f8fe702ad09fe16d825b85de0c5a0eec2af000606ee5d48989084e055e052889c81bf0bbc7bd400396b22e34001804186ce16f2001cb59171a010400183671eea16241458505058a04b447f815680830abc001cb5906ce08c41868733022a13c46dd8f0f0006341c6918d2f008206ec12d80df04fe197c31a81dc971b2e345c9c2db05de0a1c46889f4971b242457782ef050e18443934b8b825a20225c4c2af06352e0e096815490730d4c41c4b719b1a07f25aeca2916b92dbe432895296cf26044b64b6588d210ea5b0cb75123d2d7e4aa864912ad2d7650581fc96b31c2c7c68ab08f1f1e3c4b54b53929a11bc4bf4a1d95761bba50dca1d1436187221bc165058d036e21b80da96a3172c12b4b4396421c2a593c58d08ba0a640574b25849e0a94060823293eb1c9c75b485191423cda41fc85113ea11b441f48e791ba11a44734b219cee2ac2481c4690c9100e62dc80389203240c2a58900963f143c3454b1d9dd22c6e0d788e890a7214c1d588449633181461d845a96170dc4620820318a52c262db84e51d2e145a1dbc3b701ad19c612086711e59274e4e589df0756274a47ec1c711f92c166898fd4878705941e14b03881e14b2580c5b7169e130257ec0c104e2212c1f18252943f128424a8a1e95bb076457c4463868e118a4bbc977167128f651e8347144d2ae61b0850480d7285c0354a7781a63b9a384c5910e1128b63da86fd09dd0bb60f685e0828b00cc1768144942728b42ce8a12945b163c53b85a31382127c4ea86ee91e323c451649ad8ace2be2412c5b50b6620940d489ac80d301a42ef4a4d8aa21702516ca2d0aaa2432503c5510aa6234a4fcca0713d20eac4fc4a41894e066a0e9cadf1482074a522ca4d148a2ae2526ce3518c60e3471b4a45871e0e246324435949229142ab8a4c867b162c19e43b98c322b745b0867d0869090e2758243077129062758542945716bc79a437387e60dca50bca1714820d041a28a2a942f0d0c1a28a1693b706a40d389da90bb135c57c482f90ba06bc4174a1b892a126c50d4af98b2233720e9c38515be03540e94ab998ce0e2c71d4719893e1c621dcc3b90a9128ee19a845c944728ec1a08a22941f0d0c1a28a0e8c7f11a431f8ab895ef22b445849b5847a3c141c58ca51966000a47bc5b909ca245a403cf7b1369200640088f708d6201a55cc86510a12ab6017836a953320242824a959e7a177a548c4e30a0929c62518ea083b7076c5384a8d98820e2461f43cd879a307c7788c36879b378c1e68db69517016c1b54a8981ba3b522c9c59318852a0e7098e110716313a2c9cdf7071637ea009c593002506d607081b494e70e3c1c689a10412373a19ec589067922b645283ab115929c65388e248be316442f84a7198be0e2c7154a6f9ee60aa2536c5930c3219f41a284f30ae22d8231fc71908ea18fa533c6291051299640884931029275655d89d493fb12844fe4a63893e12544b243278b4a1bbc37886c5064d095604b809304a9296e0d7895887970f2c2f04a578c82095a111c2dd04451f0e2d887c285af16c42c78d0884470a341118ea505ae0032523c33f034128fe29388189473204c23288168283050410748d78352235a51bc4dd122d28ce37786c50e9a389a512c4a5150d28861c0852c80fb030403e824e9423069c40c4a0d89363ba2505c5b11dd1280e43c81d9116d216e42d898493af1c6c4fa47c38a9e1f0a415cc7b1056275a404c4dd1011119e232846682ef15940bb432d811a0cb21e5c2cf07951b7e12e86de940316c454141398b3204e2193c591064d21a60308f18851f16ec147437781c60dda02fc4a100bd16f616f8f8083e716c40f941778b7a05da307c0e5204d0f0e24983c2857721a4307426584ca0aea39ec2070e7923b62a588ec8e5b127439649fd892a255a428c46908ea2142058c0af1d5a02c423049fb93763ba24fbc46f08ea205a4f9c17312bd279e255887693cb220c232887e93ab125450649c1893e34b24dec97d08ca25a23e5c49f0f9526de523846514b526be725896a8fab2ee43ea461587ea1852470c54f14c504a6094880891bb26bc46e854d11c126be2a7855513cd269e07482528e1f166438742138756084c04e8cbc9227166c2ec490b81523fe2477c2dd1097212c12748d19142093a463c0330c523cea459c42f1f5d1ec61a987b0914f140400b48a394ee2c4c79747b189ba0d8c3d8489d9f5e044244dc41f081622ca155c2ab08b522162cb85b909be27fa439c19f0991216e49182e7126d) (ReplayFast.packedGroup 6 0x1b84237875f1295005e06380cf00062aac379809f0006031c389801686ff00043a542eb880e0bac06380030f960dfc0fe89bd1415101e06380030f96131c175837f818e000c39442eb8006033c0638aab05d6000c06387cb098d0bae00180cf018e2aac04fc55506fe101c0968003018e230c4ba86f30cba2634492809f09560bac20c80ef13662742203c40706fd131e43286f31319101e00180c714210dfe0678003018e24e20ffc00105c106565928256818f0dfc063872b032a276433a41958cea031c0ff84a30b32131c0ca41ff83fe0dfe06380cf0ac907fe063872b1dae1bbc34d80c703fe25545af841908d2250a0ffc95508323a32083c09d17b1031e063810702370c042f041078942031c143811b0aa221942c78327068608ec3478bb50ad216744c9887711ee25ec2558e7303f9031e06380cf03fa2b3c083840703fe27f42a8858f03422ed477483430ad21b74379837f0af225cc239875f102915e64f38e7283ff15442c78a2903422ed41a38569123e1edc4b24107818e07f45678551019e193c2508941020e24cc2a8858f03422ed41a185690b3a1b7449d887703fe24d2083c1fd0cd61b0c35581068543139431740c793fa0a842038551019e163c193833f068e0d0c36e85790f1e16d45da85c10ad619a437980c706fd1e3e0228bb50b3a249c564875f10ee26cc0528fde8af30c9c2c78b610dde342c2908578880f154408d84a110ca0c9c19f8cdb035e26121bfc59d035e25fa08dc5511452219408d83268543033c2a889190c9e12842da8941064e2ed41a383430b3a24cc36e893b084e23dc1bf82170542101a3abc2111ee11d362d988808acb296c49843278b1e0c9c2b38565170d1cae3798962831306240fe472990ae256a370c81908e625f2347c5b312f517de2fb8cda824704b409187c68d031d043fe467593fa219231ac02f116518a62cc8a408c2b16c43ef42ab884e0aaa303c49d0d01169e05f88ee88cf09b430a412989ba04a220acb5b05f1032e23280ca83ab0e2c5d940cf8ea2033a0e8cb710b3a261a00ac2110029046e1a38970819f046c001898d12c6033c4c281d1035220820e8c46712e212842a881d103aa24b20e8c58f0b6a2dd450686ef08de27c43af8952819f046c4b184a1000626340e8841503fa188c41080cf12e21d340d0441592c6000c4c686231042033c4b882598b32096208dc1d1023610545548ef512b22d8c15781a91021105616f832512da039c20a859904b21d2c0fe8f69096a11f4241854b0406193c43e441585be2e24514859b1dea25544088bdb12ad0b3e167860682370744001895b082a169c2cc8259023607f220ac0030829169e4be8b63055e06a440c441592d2166c16f8b891ce220642d3897484b316e453841ed82ee26b45da41d1800607b40e8888904b205dc4b188cb11e2163c2508e9315d6105444c899283a307b40e88ed70dde16bc308c9fd1d3d074645d855103a115e64ae834712d507b6001898d0006230c2cd85af03da1c4c5da4367868e0d0c4eb431598620e2c6e542fd868e13ea10ccaa910c907b62aa895a83a3219425088ba832b154c45d4095941e288a00bc865131900462dc8016800714640ca81ed012a004437980030b42149c0e881570b96123415b8897104a2ed42ce8b5283db065404a80110b6e005c37980030a4e07440f6858f0b52286c37741ed8b1e16a450e882c832b149c04a81d1002216dc00b80030dc2000c00880950de616dc00b84270b2e168458d8001056e06541b34017955e1c2c44281dc8023005c00880950a4e0bf421381d102ae1cac2e185cb091a0c54282844b09c23ebc3148053043221940f689528433095c3084017812a149c0dd4011812a149c00181bb03a220c404a852703a2005c17e80030432000446881bb0b420adc00882e30af22974416855710a90f26293824f012e0c5210cc00305fa3b5c37780950a4e06ec2c783c90431158e213830a87930f242b185bf1435158e2d78b1c879316bc2508b1c84333b5c377858f138e21944e488d91576234a00bc0950a4e06ec17e80030b2e16842828d7506c60d4c1e4891713fe0a242f1868f0fa2268c15b801704310f262e188ff01e6345a0ddc4a301e606ea17ec4df012a16e455788390e15065616e830107923c22083c931032a2dfc49a4095812a158c17e85a10cea04b42938001101214140838a5702a50bf62b18001012a0bf42548f1486cf2c0412742fd800618d404a83670ac600045a188d10b420adc08a80170eae0b8c4188d390af20dec2ab882c812b158c00083670c6a2d0c46885a100060adc04a80178002095c04980e7016e0bf42828729002d0bf600088d10f1e004204ac287012a27d415482fd11351926220864900f5005e2cb850500ae005a3c7cf7b049d1ca603e8a4e8dc3215c49846758a4e21222b1cb590c6a149c33a88e7109a16c42b1859d0f1d19d66b98b5c8c6b149c31a463f8b363cba2b1c58f0b4a2ed437789c10ac6275231ac12d1716141408386e088ab0a1c798431b8b1a01be0378542862f0dc45858c348007149c0014123855e048a001c751000507b623781ec862b109c1a98faf03b907b623a885e83bb0d8c1a98a6683a33fdc4d1812d1ec620241a9850480830bd418a400396b2000c28c81dc800701040018b5903da18fc395845503a2))) (q (q (ReplayFast.packedGroup 6 0x1a0c74e86370c2e11ec6c280c701ef03dc3974035806a37a46f688ff187a0e3447f8c3d130232d402d807f132a17e42ff8f0b0c6e0a7c218811901ea03dc0a18d62853f37b402184cb00fe11da01ac04308263a0c02d8034845737c41308dde808708ac05f804307b60a92021c29f187a0e94021429f996a0a7c6f38043073237a418f838700fe26542fc8efb06e637c2115cdeb053e379c021838707320e946f68de9187a00f411586870c0609a2191c3c5078e039c65a429f873e010e0218e8b153e37b213dc39d187904d64ca8c2d1969010e05f827b026a379c14f8deb0642010c3de874f1bde37a4218807f1bda0e241bc4043826a0a7c6f583871bce0c84218807f119a1ee465a8043078e0d2433b864b1df6180c11589951bd20e6c61e429f9bda09ec05f83f7084204d419c8e89088e1ee465a8de9070e379c03f83a5187a37c44ca83f30bf23bec75a4135873e09ec05f83951bd237b402d807f1e8622a434c8deb108632d409a8083187909ee05f8b4916960f143aa83e106aa016c221835d196a0a540008759010636bc03f8c3d1bbe27bc0d2c23f01b5050e30b8d84826b0e3419183eb1dee265207ecb7d0f6101fe09980bf01fa30f403f8d63026a1bac686407f81fa30f405f8ded028601fc686400d82f2003468640fd828e37b2006c175001a361205fcdf11bda02fc6f38ddf04c203ac61e806101d232d401b808b01b20e3c13485f901fa37bc1fa81870d4d03f607580e9196a02fc6f38c3d006e0e3c13480fd02ea361207ec5f91bbe09840758c3d00c203a465a808b01b203f435381831f9e358a07ec0d901d603a465a80fd01762d245a583f307de37a46f583331d1210440bc8adf1a1a11442878f670da903f630086611eba377c1308c3d00c227bc6d78179047e34340ba827b1b0a069407b8561108e0fd46f740bf9bbe09840758c3d00c203a465a8037011603645a48b4b017e37a41f98ded071a09a42fc86010c1e1a9c3308de5030e06040c18def1b0a358c07e8daf047e06944f7827a81fb03f405d829f1186199a124c1791a1902fe1958ddf04c203ac61e80e9196a00dc0458b49169637b40a380bf08ae358c12483ef1bd60f5c7ef424983060cac06c80bb10d2179c4f780ed1166215a05fc0e9196a02fc0ba8b191b09085643680d6826f04dc06d4131818a04c20e5c0a9015d01962e185b90b760f1411a8065039612cc0ef850304923dec1f38215074e3ab42f785fd1e7e12e41da84b5077e17ac1f9804303022bca259c5c50b0214141f0825680cb171412785c504a608d43a285ef015e0ed425984b50ab6060407285eb0da214dc1f78065090524360ae8ec8889f128c22748fb884a23b2478c19b1f4e1732474cfc31835222e25583ed111523662c785270a3223a446e8f7c8f0b0fec3c248ab803a3fc216dc08f115508a626f854320120cec11480c3082e0eea114c5b905b62e84804833b050e2b2c11480d307b20eea114c4df0452236213cc27913192386470890c91df067c2ee48c78b2e231a169c28705a5239e2c8894a848f336c41f402591b21784293851915be165c2c58585004a0ea47e5824711ce1162474c5a51dae23a2473ce871f490ffe0d78930804b026446c81e10bc6149429380250a322b7c1ff8c9b11cd23a62ce8a0491cf030c698858b15a2029415b89ce91b30cec7c5402589fe2364473802f02de2acc423802491cf0f041dd8a7f14ed23662f98a511d8a0eea39bc737125d234e0f081df006522362f788ff0a091b7e28c852715bd0c4e12e8203062506e60dc86df0406401a416ca0312711d5e02e873d80ae095a39ac5bb0e6a20b2337c5090e7917562ea8c6e80772ad42c4803a8c2b0e9c1648211111915ce2b987570cdd124e24986149187114c0e348b388a2071a242c6ef0d5a12120e0c1c11e3522766268e0d07163822338c2770ce11b3e53986cf0712314244dce9b0781226600d8aac912f3a6c1dd46138c26095a215c42b08951b3e5858dc087e3331c5f5838b1989019e030806718b90c566b6813b071635ba131c3151b9106f66f483f11bdd019603281bc848b238c13b8244837b06f413186ce8183228410080c11095222627181df0a0922060528e9482070a2c08143c392f223244b0892b03fa3bcc1e1409b8946026a3bbc1d70e1517de3bb85f690fb155c2a78a2a90bf136c50045459672151242bc05d00651836272860d0a8921561a883610bc517de800815a824717dc09147cf8b221f3a41cc427129e026a1dcc591068a0ee2418cf510ff907161458faa81bf094c12b81c501bd04c6098864c8adf0d144aa456d8fc20da422544f989d605ea1dcc3b90ada15bc5e384f8876f2d3c12742298a8a08a41db8542905b0a1c35142a18b720a82412c5ab094e03ca3efc0070e5d1f4600c802b06d63eca3e5c5e10bbe067c3fd47c799d207f230dc0970c351ec639586d48f1f28e4236847312cd07560ea8bc28e5700c45e446e183ca033a36ec55315b919d60b2895e8cd7059444a462f9dc62ed22bccee30af117062d084f10a5915e62c88045808a1872242cfc30909159624a849b11f515264f98100898f103c4a444079dc61872175c3451205074665d82c2818f005c00180c712b501be2c3806e813f0e9c1088548802f005c17580c700061c4c39484c712fa07f42d881d11782) (ReplayFast.packedGroup 6 0x6d468e830f199e38d47118037052e0ddc6fa40d78826000c055814d006b34745f7817902ea301c07b8c268017053428c85250156149c0218413004a13c42658d4301ae000c2818d1d001600d46388c7318d22fbc0a983c708d2210201ac0e1028e393c7288e4d1c363904668818707ea09841c7803d011600d20a3c15303b626840a3845f071e30ec3738ca51a81051e04880e100c2390c6698e531caa00f41e3818711160984434816904ee2a22005c269001611d466981750276369c61d8d768017051c048806104de390c6698e531caa387401e8321078e061c445834b001509be236884d13da0eac4f1426998e231cc6348bef08ea11b41e389e281af035c1348c7118e631dc4fc846b0de610d2134c14713f201d457b4147828e393206bc84f107a211406b87f9068231c470d82091c82140c6e94245998e38a40338e2d1c0a384c71183ed030e2c520a9c83710760eac419414d808624f206bc85310c502ae2f78043111a146429383370b0e1162054c30f1c7d013614389f4808709a425e804d0086134401284130956035c292826f009a165c73183c2809b104c012826f0a3212f44d2852501ae107c055804d0152075c2818cdb048a336c20c852504e62f440a982b68153035c1378413004a3cf428c8525083201342cb84bb083e13440548e8700060cdc0a682e105720adc6ba8152857331847178e311c660d541c683b312c1053620980251e7a09bc28c852508320cdc06b804d09fa05345c582b6829b31840ed8e2f1c6237341aa80e10571013620f8413015617a434287f7111a1a2c0a6804d04eb30ec4e7426f883e12ec25f84130b2e134413742698826009479e85970032024c05d8527010609a400081cb1d0d09a62098525003200a40f180030f51035e06b80c9018a02ec00c8029082600942cb8525097a1464268826904de078c00142698fde1fcc2ab87f082a714642938635025a2e2c162888d02a5035e06b839b072a010e25f85970a4e107c2058413004a3cf426880a90a3209a413980030a0617bc1ce83191cc63e5c0558bcb075e336c13a86c900860a6c0e08719073e21944da88dc873f20fc3df439d85e61e12054c5970b0202bc446819f015209bc399439b8a3213442928991004a2db4152c1fd0aae2662139c3370be6236a06bc4d10816107c209859701ae12fc137c00111e2177442540d78a4a149c268840b0a32107c209859701ae034431a816b04de0a942f48b8b111909be139826f11e22cbc0ff42a581560a9417085cd015223c2152c2870549035e20f840b01ad0e56261886d075d0de60128d42848b149c122875311b10cde46d8e83066d08ae5a6822b13210dce1708ba0866f0cdc282422b92c22664115897886ab38546e6820918c10096209802481af12fc06b434987e614245d24245848a227a191c4a10aaa17b2122c02313d2238c4e2809d04ee2b04122402589be16e42cb85190a4e2c842828fcb15622b7c7ee841f06722e7c2c685dd00490c7e432848d05ce1cfa16dc1d7018d0b462cf887c854b1e947cc429f835e235213dc2cb166909b641888188093012400142698b2e3a820b9c17902e618541e74123855e048a124c425090908ae24981fc837b14bc0ce87c7000220c20cec49b0826205a0b8c72502b1059e409881511f6205a0acc86d0f9504d6466881282430b8c173875d1015046648980630a760b8c405821105a5044e292881881cf0cd422c40dd894a2efa05fcfc118c101fe10f861280c70b9c3604047984235ec1038d7c80870abc090400d85a23dea004c22b022637ac0ac8de700120fb40c38091001a34346f680bf187a05cc6c280471876010a023c1131bd602440ac8de700120fb40c3822b017e30f40068d0d08720c8403f838707360de46f44009822637ac00483ef1be1010e0068d0d02aa020409a4009801237c201ac06100850026004803480873b641344009801226046f340098012018c6b1800d1a1a05cc61d8d848013044c6f580911bda00246f2818504da02fc61e800d1a1a010c09a83870c81010e0898deb012237b40048de5030a09b405f8c3d008e03740214047822637ac048818504da02fc61e8321001a343421c80471e8e19ec1918348817f01841c780e11db20462004cded1bde044c6f5800d1a1a02fc0cf83fb0bba37740ac8de7008e10e41908009187a01841c780e1023217ec7ae863306920f1c65a80931be20b6c0c081831b0a358c3d28914801337c40ac8def033e02fc1fd85dd022637ac6ee85371bce00346868ddf0bde36bc57a81790ca632d40b38009078a039a0acc00d1a1a260409ac179196900d601a8cb4822700d47e68cb480871ecc65a40358492003601a804302b2336c0068d6301ea00d46f38ded022630f41c7813482b300346b180351bce37b402184cb00fe17fc31b8cdb022630f41c7847b006a00346b1804319b603d439781438826031a006c0351bce37b405f800d070e0e3c13d413580fe04d2006cded023a00346f480351bce010c265807f017e050c61e8159023217fc31b8477086204520a1c04d02e1046601e8268801b010c006803519b5003600684130085003605f82a5196a0dbc0068d63023206f40ba8adb1b0900366f680351bce0e2403f8113187a26542fc8efb1fa237bc0ce800c823337b401a8de70712010c265807f1122)) (q (ReplayFast.packedGroup 6 0x15444c187510c9e261201dc9830ea2261476b86ef12fa09fc01d85788097248c01ec9730b1e103201dc5530aa2152c460895903fa1d4429082df130a252431489731dae259c2fa82ea802f25645548535002d00de26f8ab106760eec06a8544806b0adc5374029957a000a007c00f02e2009640880291032009440f851f0a56206c01e880e80532044007800b0a32205c40d84990a4a149c40f880f0b3a02ac47a84ab1c32002c05e400f904200dc4098029001e20640058817009600d440f80790b36168c26f8249102900d6089800f804a207c209800f007500a601b8821102202a429280350052206a054c0371026204424e8f59104216bc40f80251032002c40b878f0152203c1a08479016a1ff40fe8e5d0dde1994349869b1566110421d880b0aea05ca01bc0d7102202a401b40d79042035c40f80a901ed00de1e28037102e002c2518819004a207440f40379042012c40783c5006e20640708525103d03862cd8aa301c103de0128819101e02ac00588170f1a2052070c651095a205205ac81f004a20640058813102e16bc297807910221534303403b8a5607f4292803b103101e640b81fd00f220640b888210096207c2cd85a30dda398428c881b0aae06c440a407982e22084054804b004a06f440f803b084e1b6c0fb8fb90b0500ee0b3880e801f009440f800f102e012c054880f0b5e01e424684a7102a204c25683450c923d2c3fa86af0d3e05740b283a70cfa202c01d868080f3135c012881f0b2a066c00087fd0aa606743918a6d067e04d2025c0a9101e02ac40f8525103202d4025807901af129c0d140b5882602a440780ab103e147c40d8525102200a4251881c8157009423788190016205a054c52b103e009451f4079902e00de408849909e216bc01b80359032009428f881e80532064012881f0a56203c409849d04a100962d080350b4200a401288210ffa154c278817114ca09b40f64029902a16cc014882102e2204453285ad0aa208743048bb48053168403c880d005204844058bed102a12b440b8413063e15444084079902a1d444108ed70dde1a6c3928c9b05c60bd41798bed081212b4407881705d60964409403d8aa2086c3548591092e205201bc7d9103500d601b8821006a206c37981fd0b1e205c01e86ef0b4a16a42b4846f0f1e203c43b85ab095620447398814807b00f4021c2d703f900f624d86f3102d00de40f8035103607f42a585b10b36139c19f8521101e0d144098cdb0e22205a01ac1fd09b2152c40f8035101a342c37786ed0dae398401b8821004a155c08c403783fa13642a5859d1cd6075c0b880c6806b00d43a88820806b207c68586ef0dae07f426c854b0b3a39ac0eb80250aae1cec29d4025804a207a014c81f101a048401488110aa23f1c40d82db1cbd00a616e85b917da20542568a7f102e15ec73340259dae1bbc2d787fd1d3e125440a400f8a3e206a005c02503fa104c007800b029a146402180250de600a42d880370b62228c2a68a2f12ae25545ed8034806f16fc50940298826003c001800b0086102c20f803709a6172c1b780290f4a0a1c06b82d4805300a400c8b7703c500de02184d30b96104c00780031a3a107c379800b06de05340558527004a00dc01e81df1ef6212a01ec48d0006140c52886c902de26d446e8b6e806f010c269848d0de6104c00780030a06002c0a685190156149c2d88037099a0dbc4a1846907120e345228a190baa31b201bc58f0ad2166c2ce8a2f016a1edc4dc403586de1794408400f804a149428c814d001e104c2e7822a801f1bcc6f9400b8016149c28c814d0a4a02ac02184130b2e107c19b88db09fe007c21680a7154a134c2e58adf03963cec56288f304ea0a447c8400b8086104c012800b07d20ea401e400b8a4a146401b85270086104c0128d43006a002c70d89f915ee003c45083710a062682007ce211c3e380429b8a530902035c6c9400b806a00946a180370016146429280430826003c7278af70412081c6eb8dfd1c5a243c1578e3d061e274a007c03500c202ac03c80251a8605342098525006e14644c8800b0266149c02184cb030e02a47288261001e37e4103876101ee22c2007c0611142382c4cb824d0c623d740da800f061e374c4878e388153264426589f915ee082410380a901f628c45298a4906820382054cdd91bfe38bc48782af0152274a07dc09100c2098407bc557096d0386240845f1876368c2818d80806b02ac0128d43006e053428c85250086104c63b8c7101c222b429b8c4b114200d418b40e198ea294c2408c2701af30ec22f407981c2039462940378086035c1bc803d01c200da01ec03d07da0fd4728403d9c9e0fbc72b40378826000c1bc80fb01ae018400581330a32010c265803701ee37f470f890f1c7a0614187860f0c5a06d201bc41300060de407d80d70996010c00581330a0600dc01e8079030e06140c18e2d1c7a0a646bc40fb8116024468e8cd080f304cc1bb807904d6388203cc06102661a9c1bb85f9134201e207bc4cb0826010c00581330006140c06b8379006e13fc0558559029a14642cb80f711422d1c17280d11a3a0914149858d01f6181411e40f7807a01846fc8de11bfe02440c3826114aa21a431681b51a3a09dc4d48cb6806f01847208e451c2e391c04883ed01ca061c1308a550c5a) (ReplayFast.packedGroup 6 0x3a403384fd0ea200c2033c503066100c62f089ff060207742db84a906e5001628c886d000a08045a38a90800b149c0db81df00620014033828706021c9c16c40678bc206dc0ef80310a4e0014033814701d601bc14c85b70b2e177c229858d03b613fc4f7887a80df149c0db81df006200147e58067159e0bdc28c82a90c6a149c29285df056e202401889a3169a28d425581b703be149c00280671f96165c660850511a600ec6b98a9f0dd1019e7e5814701d616dc2cb858b0b120a2c28285e10522223c737833d0daa05440f74005828e03a407580d90a3221b42db85971142049c29785e109be046c44280b500de3e54148888f00d2002411a806710f62f44541826104fa197c7ae8f6f03e207d400280bf062a01da033c1e100ce313c6c88e131ace38540c0850902760492033c067040e097461182a318ba3184046834883c3019c1f88bd11506022c130820705460d2462e4127845a16dc198888903c213041438635118d00c60db81470a32131429385b70b2e049c1c286df0062007c27083350a0a078c00089a70a860f2a0f7ccdf001d077e0db8158837b07f42a788b8836f1d443c181b5835e00ea0d1c4d70db906761368e711e1e076408c40f991560e0c2138111004e03e47b3828f11ee062607d88071eed061e39e836a830b070400741759156016c0a2417386da3e220a6c14d1cf905c62c98a8d071e0e346fa4169840630ca0b3c1670ffe06bc4024167834e235a0b1c29f12cd057635e81fc82a72684219414d805a009c2148898828f13141d6821482730a0c48b4135891e12b479041218a962cb208fc471036d0466085887e82270d0c2b7410d89ca13e205cc4a1017103ee19983fd0ba61b4a07bc59108c503862c8816281af10b451d40d599b60aaa009c491002502e62aa83d481530e1c400409f8016252a03cc28d0581012e003816a8077018c4c18017007601e44be827f009501e62938063130600ec4bf859d00f2220c00b894908ea01d42d186f50c8a19fc04f8751130a0e4c1c88557067e14240fe87770419027e02f801705be01e4099807f00c6260c4a48475110601d463e403b8a32018c01d801680f3205c02f8623002d018e76080178f3601e40ac806312fe005c28f898312e63aa4108805f1f8e248c4c2885b1dae1bbc0b28665058d01e6031897f013e25642a8805f00c625fc00b8079130a2aa428f828480f33f1c10e401780c625fc04f807903f2260c00b81fc80f307e44c1807903fa018c4bf80a90a3225f405c84a70b322524031897f00be1e6c23a899d102e0004213810f1fee043409c84ab0e6a29a44c240b98a9616c47718ee88153252451a89670be2027a03cc0630a4225fa031c50703f201e44c189f10dea1a244c2893700be02a40fe85570a1a018c36081ef12460b8c02640a981aa141c0fc8079130627c437c86730dda39843778665130a24dc02f80a90d823b0c188855d0abe039406b82270171035e7e5897d0aa22c0c4ac40b99246061c3ca879904220b1c0b280b881ab141c0fc8079130627c4377858f130a16bc20340bd85c60b4a054c05f05c61d7442d407983f2260c2c7859d00f228d44b385a50dde1b1433280a912b21a944be80bd03fa16c42a6861c817b165c2db84df1f96046c2f08ab10bbe084449182e306520b0c141858c816b165c2db84df063502ae2a68b9c81531e6c0ac4079930616743cd807912fa135c0ac8959018e075c08f407980be260c2c78d0b0dde199403c8959157607f426f8fcb14fe084449185e105c610dc4b9407980be16dc181405f807a260c76080a9007a260c292897d00f225fc46088830e821b3432c8553057a017c49b8277048208442a340a9807a260c292897d00f225fc46088830e821b3432381e5057a14ac4a48adf015224dc13b820b041e106c03a82b3102d02a603c803d130614ac2928883129225f44bf88c1015602a432140ab80f200f44c1852b15be14940f282bd12fe0ac420d40a980ea0ad440b409f8a3225f203cc03d0a3e260a02fc05f007a14944c1405f83fa25f415e8ee319d100f601e805f12fa23042a9809f12fe167408d89230b6a18ba02fc03d0f36017c03c8fcb1dba0be44bb800280f300f408d805f007a027c4bf859d1182248c17085b500f225645548555176901e62cb85b70c162ac202fc09f12fe167446081fd0b6202a201ec9850b5e027c4bf859d118200f44be85530c5d00f604f88c1007a017c03c40a98a9e18ba02fc93712fe167426f888310b2169437c86731e5a0b8c42d84551bb500f602f8597130a16bc04f897f0b3a163c460879b00f216e43858a510be602a44918ab1074e169437786f10d5a00f419185bf12b225cc0b2848b14d6108c4b386d515a502a61148078813f14644be88c111060af404f85530ea2178449b82e3060209dc338892306ea062204fc519057a220c460897d0aa616844c2859b1dae2ca437781fd0caa3aa401d82111eb624da03cc8c11dc6027a02fc8c1130a168402f81fd0a9e01e41ab835d146a2a7c589409f83fa153c432898480f3230402f81fd0a9e08644c2405f867e23044c285af0b1e137c03c89590006075c02f4079867e26142cd85a106ae0d7454f8a9b1f45017e028809f00bd012e3a885a100f227c4377869b0096154c2a588c103fa0b7c314897312ce0bac263407992b2)))) (q (q (q (ReplayFast.packedGroup 6 0x109c2c085c300ae020428b80771e2e1132040c00d009a109c2e18093043e02dc0408f17052e3fe4226408180ae160428b40778b02030c59980b70a2e0a5c14d80b080af170c21383810706111c0008b771eee16dc02b8873084e1604026803302ea112202bc427001a170c36c804d014e2ea2026c00d012600cc21389a31fee10040268057070201dc2db85c31eee21cc2238f0107c21e2203bc9a30702109c2cc81c716fa001c333856280af3fdc4d184010b3203cc1c285c3066901367fb89a3080204b400680930066009c21385990b56085c1be88fd0b023ddc0418448801b00344d18057072e013202bc00d025a00cc00084270b322b2422385c304aa093c06b8b4f0d710136026800d1346024c00087b51cfa033419580d4809b003409684270b561d543f0835f02190036006804d084e015c2238fe7014d015e006804d0b56024c01980270002109c2cc85c30946245c060811b0446015c27780d713ba039a02bc427042e277443b404d812600cc0138001084e166455f80f91592208c2e1835b017e09543878076801b0134000800d04ae015c0408d1680af08d4186824f04ae3da4040848308fa12d4189825d1ed60394753400d8002093c0008255025200cc48b8511084e16644a780b5004e00343878001016a015c12b400d825e040c00682ac8253024c093c04d0a5904962cc8a2d122d02d600087ad024e00cc09289170126009c2138599025202d474b84ee816b02d40198125122e049c274817a825302d43e441278066049405a859901ad049605a810d084e170c223410d800209540498033084e117422d832b08023d8c1b4810d0b6e3ddc127827110e6067c201410d884e166403386a28193016c05340c1876e065205ac0010f5a1e5a049c033021a245c2938b8b018202d414c804d01250306019810d122e149c40440b58066043448b84e3084e2da40268027000203242d58acd06b22b8c7ba84ff0182065473280b4819300cc086891709c2138c2138b69009a16641538f75025e049425184a70176234c5b180b4817702ec0648420824b04340008ba0821b170c2c080650066009c2138823088e3c0c057808385d23c0203ec0b711f2020a026c033004e109c2cc804d00fa0d741a98359021a16040e7851b1e0602bc59382990d8d043603e804d00660004213891716d214041e4407d9eaa01f455f84271fce0134053c067022101f60268033004e000421385990b86111448b86fd00ee148c3ab856c80ef13bc47e83b6809b00cc0138001084e233436d8ac90b86073c7aa891711561b8c440819500ee18ec288804d163d01de0008b690a5223440bd804d85320132019c589051600cc03e89bf00ee2b247aa811080ef01f40198589137e01dc14580a681fb2d8c1488c9a80ef00cc03e807719b60a2401380011fee12ac28c80310182214409580fd0c7e163c2d286ef007607f455d83fe81fb26440da89cb13be27844e98eaa814f0444564407780660a2c14480768127326c15b407d80660a2c14482870b0a009c00084270b321d5456480fd032901de2538fb300ee10a4088850a80670434144828b024a024c019858503ba1cac1a78287004e000403e80a6824b0004086828915f6095a086c0010ead01de0008427014614fc0c64027804e0a241458077021a049404c80330666268c0884125804e16242a1410d80ee0164029833080ef01dc17d80770662015e02b8ac880ef009c144828b00ee1624310854280ef009c144800100ee09542154077804e1624563807681f30d345644077804e0a2414585b900ee07740f44077804e0a242154027804e16e448b84eb09be13b40008ac900ee04bc5fa825501ab1cf40194077804e109c56485b9122e137c0008599021a02fc1ad8bb10071009e2dc891709da13ac0138076816b031c03740778002109c2cc8b770d7201da013c5b9122e137c47b8001025e019c01380b505ee0352013c5b9122e137c01340b5855a3c5c468407796ee16e405286d50f5a0442013c12f005e009c016842700ee02fc18582170a5600d203bc12f051600bc00d8027005a109c2cc8077119a170c7ec856d16aa051203bc02f0036109c033856c806b04bc145802d006a2f9a033c0bf00cd01be4ed882e80cf01bc31a802f004e006c0168145025e3f64200853900ee10bc150806714a200044c080de80ef10bc145802f1eee2da47f6406780ce01bc0978fd90c6a006c29c80b5010201dc003851b056d02d60378067022a02d400d8027005e10bc0978fd90a7218d4150828b077a0da451b821f039502d600d802d06ba07a2037c067085e04bc017801b004e00b4042806f151639f42cc84a71fb205140ab82a1080202d42dd85c51eee174c7bd82c10fd902d6097828b0b323f6421784a71d2e055a03bc42f0516071405b863c80df165c033801b010a04bc0178115088a3f640ab880901f1019e017801b004e00b435c806f017e3abc44c806700ee053c05a814480ef10bc145802d166e01da033c01b004e00b4033806514a102fe09783971fb101be0168027005e1ae4097801b03ae01bc0a78fd9028a0e5c05ac12f1fb21004217828b005e006c013802d113218d429c888502522da4147818880ef2da47ba406f825e0714017801b005a009c7ec814508023f4a033c59710aa229a018c1df000a06dc0a385b70b2e) (ReplayFast.packedGroup 6 0x5f401181fd013e048411d417d92a203e408680230b7e05f44a580310dde07f40c68d6b12890636519803082fb002c086c70512a203e4086858f004600c437781bd0c39043608680051295043607c89510b1e008c01886f10e0a27642f640f982fa254407c858f00621bc401181890bda0c744a5855102190626386870481f308ec4a8817d1296062407c803b031a009c311895102fa252c0c480f9106a1e344a3418d92a205f40c488b881f303e400782af16c622e20c4c0310dde252c2c7855302ce251a0bec95100621bbc356817d001600ec11481af125d05f6005803b01c2254c558891b074e19ac4a3417b801a010e379817d02f600c402186ee82fb042c0be4187831e259a0bdc5a101c205ec2f08b5b060e14b20c0c2e31f3105ee08586f302f6060401886ef0de6010e51a80428303148438d817d0de61d4401d818f00621bbc3628893068a032c2b884f710da075c3e580c682fb1bcc0bdc75115550116531804482eb163c022417389ae136c53040e1800a03820b3c5b31ec1055e75985a880cb35940c3400580ca140c0058005025314940ab80c30252149c0d7892f128211bc3c6893482af030c0058ae682a3002c0da40938a4e18d2032c09300ca165c00087030661024e29380030a4a030c005806f025a024c54c40df835e2502061c52704b60b7c00581511112055c45480df01860fdc4258ab10465037e06f8b6282af0544444825b05be165c032860b0e062ac47bf825281bf149c16f800b0b2e108464d80e91e020a4406f8897156105462818b66828f19044b640f18b6622ba070cab106762abc7e585e11fc209c43e540b19572000a052c0310dde163c30e88650d1d00c60a380b113e2051c01885a91dae14844d98893014a20fc09680e101e2104c0b940f19366209c2098e8881c310b41998826814b16e42cc842709462ea44c482a110720292058c0310826054405881471dae00c42d4815711be03c44f58a0901c2275a078c4691432292c1b380f082af002c0068cdb03d6031a058c1470062002c2d48ed7129611a423a8a4310c22ea466d89a3082602c20a8c52113e2051e37980318b5200c40a3800d02a211bc02f4151806205442d2859d1dae055c01881511dae14744a941578a4e28120a8c147001a16a42d2859d1dae054423781570a4224440668a5e82af252c06688e482a329640668906828f16a42d2859d1dae16844e68521136d00c6018803b0b5216942ce8ed708ca11bc4eb8521135d00c601885b70b52109c0068145007611bc38d85ab018d05162cc81c71dde079c22541338b2e16f201ec03d08cd04ae01e85e6824f00f457840f981f2050a086c413128503e62e081d709e203e44d9872b08263e2a07cc1330e36040c3778ed70b5220fc12380d797522624053409d82ce03344154091822613d2047c7fb0b6e16542f0827100021c0c129408d83ca031a03bc0770599022e00581e480c7258404e88c8809b07f44b089791256084c464403d80c600f437785a50b3a1e8428c804d00c600f437780910b4a159c76b808b011a1fac0fd8764811b0134031803d0dde16942ce87a10b521bcc06687e508ca11cc23787d70e721d7c38d404d80c600f437785a50b3a1e842d48ed7009a1dd4379876f08ca11cc237876d0e421d7c3b5404d811a018c01e86ef0b4a16743d086f3009a148438d408d80c600f437785a50b3a1e842d48ed7001a1f6c23487cc809b018c01e86ef0b5211bc23489f7009a259a01ec08f011a018c3b3803d00161e742a9811b01f100f60488063035e00f2047c00d01ad02363328091011a023c3bd8ad9058e1d1c3d5410b801600c2048c0910f02018c76b87510f5502463c0810b0dde035c37780910f3a049c0eb81038d8a0572048c6ef0d5a023404885b904fe1d443ce810d0e96040c3d787bb112a248a093c6d701ae1e7453d81fd0ea2049a06bc6ad01ad049e031810d0c52031a086c06305be1d9c2a980f98f5603e4432410b82161bbc35685971cc61234005803b011a02443c88489095a12ac73f87aa82171dec00581038dde199401d808d011e0b2416381a905060b8c50a800e81af0234048810280c7043403187670f4e14943a4808b024e1e8473c879c80c7018c06b81b50f01018e03180f9892a1e42031c063011a02442ef84ab01f21ad4244879081f303e4315808d011605f4082810a81f3023404880f90c4e1aac081c79114d61e2a07cc10d020603e40d3873082073d543d340638f4e051403187910eb6040c09584950122022c2c8855107a1040e00087a7020603743c34145835e0432097c591149904ae06b8781035e1e74094c00b0075049e28f87a6821b035c3c0410b8946113c38e89811cee134c3f1832c820702cc3b840f9893e0234045817d01cf042c00740d79d821e9a06ac4f103c903362a980cd03b23b8c193833f03ae3b8c063875513ca1d3477440cd8aa63b8c0f640c18b3221245ca40b785e61de205ac9cb035e289a058c32b1a51024e4c0833081071504495408183ae1c2203bcf9304ad00ce0f481c90449003621380330126003402680770b021afc2244077801a166401380330126013402b8077084e1b9203bc8cd1592170c02c89170c76109c3cb821680af024c093800d00ae017602e80591591015e213859900ae024c3e0800c80af01340068093004e)) (q (ReplayFast.packedGroup 6 0x20920b8c0310dde1b140b880c703ae05720b8c413007216cc01886ef09e2163c06685650c3a24040d7865682d328a430e415b82b600c4377869b00720bac0be415b819a00ec0abc1af116d052e2a882fc82931f7c0634143808628a4052413f895a00e209ec11b022f0b8408b413b882a3b7403440dd894a037209bc443151504ce0998137027608dc6e7838d1ba104ee703838d113904de099838f0716227411b8dd4826704dc0998237189a0e246254137986608dc6244133986a0e2461b411982321fd2095c171079a0c5c3678a73071205a2004c0090c1503ee00480fa824f002444d4121801220e208fc009032104760048b08822f002455b4069801201a2086c0090fb903e60048ea281ef002431c40f58012399a077c009033503b6004829c81d7002415d40e5801227fa071c009150d03760048ea081b700240e640cb80122d3a060c0090df902f600481c6815300242e640a38012163204fc0091e56163204ac58f12b61ca424b405986a60d8c2f14039807201647aa8978810f1484011407b8772008a038c345004501660388059018e075c4fe89570aa207b201cc039001d0166209805880e30164005897480db1c1c60540398072069c49a4059807206d449a403980b200e4760897900621d444bd85af0de224a401d88bf0646104c4ab405b8012289202cc059018625d42098ec112f21d444fe89570aa2029202cc0390075012e557805a8073016413f84cb1d8225e401886ef0d361d444bd85af1dc6248401c89750f9e03344ab88bf05be00344b28465009600740518253042201b42ba8283019610f4011807b0a420abc7ba406d9d8225e401886ef0cca0742025cec112f225d406688bf061200241f187428073002402c8ec112f2132c771879304fe16e401886ef0d361d444bd85af0de224a426f8885018605bc45f832312ae149c121802308de016c4b2813300da178c01c8423087a012c03d406d84fe146406181d3004600c4378875112f624a42d788bf0646255c26f80b106c2013c02a89b480b7221426f8427094e01b4084405989963b044bc875112f6166c2d78ee303fa1c44090854f12ea030c45f404b89be3f7401f8417016d00fe1578318807b0bfc0254021868e1c22004c009074a00fc00488cf007a2b842e480090c8200f412b80210b2e165416581430a7900fe0118021001200fc5c8838911fe2e3a01fc03f001205fc2bf8ec6807f002472d8ae48043002407583a50012021c3208b95004205e456a40218042002201ec99f001100860a78aec801301c401e857d08ba0a645498b73007a15f4010845d00e200fc1c380591732016c0044071807e15fc2ca81ad1f31016e1f9866e80b300f414c8b90807f17240108521114203dc1278419007a15f422e882705362e5404f80dc807b0e64010c03d007e115c010403f80b200fc20980c080430084011803f071e165c2cc805908260d9457f803d01f22eec130813f01c610040778baf07de049a01fc02100b629f4054803f14f2052c549405b951e008408e8aa704c200f41fd8059017a104c07780e5027a2a741f7812b1df203b40b58a8080b314f4010caa1007a165c2cc805b080201645c08bb306ca2f8c195871f08ae0f1456a8a8b1aca2c1c5768021021a2cea02ccb8100b600f42cb85c900e20f1422b809515be0f6c283851315aa2d5c10381b916760794336823500b2070406d4095807a016c0388457160e2f5c1308417078a038c2cb8595179a0c8429683ef007a1004283851307622d5c29b814916d623bc5d140718046038c01e805b080212ac22b8bd7160e098409d8071017a03bc5e683ef1df204ac59180ed02d501c62cb85950b32025450b405b8046165c2cc807100b5025651a81570129030601185970b32016e1b2805a80e3165c2cc85c70fa200f42be841302b2277422e403d8afa00f422c405b83aa0e3c1c68baa807b171c26980c101ea402c08b805b00e20fe401e85970b2a288201ec0230b2a16642be838508b6141c01e838f109200fc0a58ae8807b038c0308bd7007a0a645d14117a016165c2cc836507c20cac545853d15aa05e457640c1a016008c2cb8599170203e41b284130a790086289802080e32f545c2900b004603d42cb8599071e0e345db8bc506ca0f841fc80711fa60f142098ad7167a008408b405ba016008c07a85c70b2e16542cc8b9509a60e3c1c680c1171e2e4402d815a822f047c0d2410d847e04da07ac57d08b6043455080a9951e17242ca8599007e29e407a8117161e29d412b8a85047e2414054817d8832008a086ca9302962fa2010c10d00422a141038b2a80430824010410d951e2cc41028b4481ef165c2e481c301ed03e6547838f16f103de16081e481bb165c2ca81e504f502f62e39002813f165c2cc87d5019a200a02dc05b0e01008e011810d1299008e0118189031a08d411d859f013e0c3405e84db0aae251c0be894b11ce152c0f98ac30dfe28ac3bf847f0aee064c13240bd81ba07f204fc23b0b3e03740c68189013e14944a588e709ae03e40fe854b140203dc3bf8211017903e611d80dd0aae07f207bc7370efd037606e80f9125d03760da809f031a14944a585b90312008c00080dd0e96250c07b8944831b027c29281890046252c43d81a3117105f6292809e821b147c04f40f99d82027e4a880f9021a) (ReplayFast.packedGroup 6 0x262a080c00302e503f60018ae6809b000c02640638006018a05ac0030169020e001808280df000c03740f180060a92075c0031321038600182ca81bf000c7bc40898006022206ec003160903560018a3c819b000c50f406b800601aa063c003142d02c600182be814f000c12540a580062d02050c003162102760018d10812b000c3d4409180061e8a046c0030fd1021e001896080ef000c4e5405f800624fa027c00312550126001896e8087000c3b1403d80061dca01bc003133100ce00188a48063000c46440298006221a013c003021608ba012c5bb050e028a00bc2e30c99002632080768007005c0018037006200f40148027029225a40638009130e167401c803317b6013c1d18024805300f44c685b9004e00044b480f5005200e201bc17b000500c600280028053024401d4003800600242d0852d0006079420780c68007005c018804900461c2c26f8009067e00a407089f10dde1a6c0018971120600e2001c01700622abc001870b06a2137c05885e30016002407089f100be137c2dc80390146108c2424031802e0384005805f0a4e00c401b88ca8063002c02f801709be002442c80e10b4200c4021827f050e037c0c080868087149c2f9801701c2002400589f10dde1ab402f8ab1074e00e401b892d02ca012c5358970806f00e4011846f0f1900c600b80090a4e008c070800b13e2017c26f8aa9006200dc01c846f0dee1a8412484ad0ca2255201bc01709be35d401b403192c6155405240098012146400b8095136500262098043002e26cc01885b900020022018c017007200c475482870b16146401d80eb0a421784011846f0f1a0282021c5190086023204ac0c70e563e2a021c03101fa146401e8aaa8063005c04a84e50b72245c0518423014e005c2728039008600c428c803d090a263204ac0170b721394051801709ca26cc7ee8338802f005c04a80c3007200c4377858f02ce027404a80731ae5027600b8095018600c437780cd146a02742c780d503fa269476688ca81ab07f401d80c300621bbc2c787c3117a024401c4017819a025404e80d5002e04a40fe854f02ad035604e80a51dc60336005809581aa033c04a809d0199035606780950f3e2192067c4950071033601886f1007a1df42c788e10bd9025604e8095014300f44c6409583fa033404a84131dae1bbc01e8713014205d204ac0cd1dae1bc401e805b012a00e2066c03b013a033401c8be501220b8c01e800d193626aa066ced70dda3984378859b013a00f43be82dd050e00e40d883d30a621c42050c03d0e51027608580430b6e027420980c706fe079204ec03b0086003401886f10b1e00e4078810b00861d4447584a7027902462328a970dde1ab434d8548808f19d401c4045895202a201ec09d007a03340eb804512aa05dc01886ef008a163c2a88168807b00c437786c5019a075c02180450296258c01886ef014203340eb86c50d7a033c0a580d50cca01140fe803d123a15cc27b8419012100f602384f1050e1d7401e8ab481ab011449840cf80621bbc36280cd03ae028402280cf029624c402280cd03ae00c437786c5019e052c52d40cf80621bbc06681d701a9033602280c6814301140678045014203342a8814281ab03340bb87cf12cd033602289548143075c0238623008a00c437780a1004603341a38521008628bc0128bdb0071033636284f709f6135c2a8852112b9028602382df00621bbc34d86c5008a033c0eb80a101de123408984f7019a15c45b240cd8d8a13ec2a88954814300c408186ee813b00340234045813a028401c8047008a009c021801701be062c3c640a1813a01142dc8047094a03d407181fe813b01142dc804701ba00ec16f862900720274043878d05c61e3c15786fa813b00ec3a880310dde1a6c4b88101020a097c1578b82808b00c437786d70d8a011c0fe815d1c4e075c19f80cd01aa0114192896d0142084435883a707c6101405480b7015d011602281fd0a9600c4378809d007101160fe854b008e1294071804481ab000402340cd808e2ddc2e58fb2808b00c4377858f001a011204ec58f01e2005a043cbe50071011e04e84f1008e056c066404781aa07f404e827f116a16e401886ef0cca021c45e803902ca011c75484e5042204e41644047813a13c4370827f010e22f42d5804703a6268c0dd883102c706a401d408780621bbc34d808700460bac01c408789e2027420786e0808f027427886e100621bbc36285a1008e135427284f718b605c445e4047813a09fc45a886709e21b840f285a1010e16ac0b180391d0a05946bf88cf0a5a18340234087813a13c437088bd010e05c61a2840f0045021e01886ef0d361b1427d84f70b7e15c426b843b118a11a40434163813a09fc3b482430b72142c1af882882b7104c37040d5813a00c437786c50ea213c435e82790b36027401886ef0d8a1af40eb80cf0a9616c438880a7882600ea04ec09d099603340ab409d813a13c401d82e1014e129406a80ef0f3d035601886ef0b1e059c01c40a780621bc405385510b1e056a053c0c703ae05dc01886ef0c2222ea04ec4f101aa027406a8163175226240538cda82c700e424a85b300621bbc06a8e9f00621bbc78788bd0d361f9c236800e82b7125c01c40d581aa031c209815b02e203340b14171850e05c406a80c711ee))) (q (q (ReplayFast.packedGroup 6 0x1aac4744007800e009c04381b50062033c010800b006e000c2d7812f0cb2041c0144027882606d2011c075004500562358022800f0084002c005004e001c3ae4005807e002402f8037009e0b9c0028bdf0b5e00f406786ff0d56198c00680490072020c21282c7002a122a01fc03f03fa03c407580cf007a00dc2d7800517be186433e80050006003402485211336008a01fc00900be00145ef8037007e00ec021804f05ce16bc01e80cf0dfe1dfc0418b168087001400180370b5e00f42dd82dd004e3f1c071805b0e9603ac246865d0112135c040403f8072123c004805f000a2f7c01b85af007a04d437f82e305ce175c486804e807b00fc00480310aaa021c01080370aa6000c005803b027e16fc2938199099e008401b803f001200c42a980030aaa021c021800b00761aec3568ab1007200f41d38edf1836012201fc05f007e00c42a98151000500fe01f80870aa2028201fc41301f900f601c804f010600f400480310aa6153c2aa800303fa021c0058243007604fc01f86750096012201fc51901d6167c34b87151d7a06a4171803f001d00f6027809100be0b9c01e86b50d2e19cc334871515b23e6c586856b037e12bc25885d90a66099c0d58f86807b00f4021c1fd0a9e152c0508030807b017c0ff803d04223f2c2a38003074e154c5358031001a012201ec5b9009e0b9c2df85af058e19a438b8043007a3af4256803b001603d4001812f010d00f62df85690ba200f2021c2e70b7e270c59f856901d6057c245403d890e1ad434b86690e2a2c32019c12101e5009e0fe85b105ba16ec004800500be000c5ef854b09b2033c30c868d004e084401c80ab010e03d40da4027800e0b4a010c0330bc20c040108751022d0086022803302161234010852b03fa01540014021804e008426283850216007c2db8045021a14b47aa8e8b0222021407b8184804f172c2db804d052a177c019804500420eb408580431e3a0bb401c80230de617840138f551d1607942f48299052e0f7c01e845c804f1d440228033021600843798026809b178403286f30952268c01985cb0b6e00841d680450216010c78e8733009a162431d812515910136022803305da16dc48b8291039e0132013c0eb00060404013807880cb0264022815915290116019886d16b6046c3e580688067011400280650065011637985b7001a00040224065800a1bcc2db800d00020eb45df8bb1011e12a2030c0e10e11010e0b5860501fe010a02ac0e119d100f621184510256054c099803c80873ae4051403d90d621d443788ed10e100ce58180218bc2008428c803305e200f428f800301c204ec0fe803909b21af43618679010e037c055403d8066147c00440338a3200842f080330a3e001c10e80210a3200cc28f803d0bbe1bcc290874f01d20154001403d8de60272019c0330a3e0252019c521006600842f085df0de600f4454816c807b147c07081e50bc2177c61880230b6e00a44f780750a22144c00780ed04c60cbc09b8e748067008428f80e10a42178414b8299052221b40f285df0a0e1bcc2db85cf0e9e05b406c8033185e36b46ad8dc700c209ac0c189b11b860ca408e8126806700840f2851f0a4203842f08299052e177c436816d007a1bcc3a780d905220adc00185070b6e00cc3da80c10d721f12019c0230b9e00cc6198343010d00ce01180431aba35641a182070065010e030802303061adc6dc8db104c226c41a1838b1b6a00cc18b832901f500f60118365018e35746df8db10d6e30ca010c51f0a32000c1d684050bc2105c2ee8ea903fa13642d886f310da1fec0468b7d0086186c01c803d091e1b72003c00d05ba01941278301012e019400380b3000a01dc00180210aa2021a03bc5af006d008675480eb0006135c0eb8a35001202dc03b8021126502de75480eb09ae075c51a8709035e0352059c0070012075c04b81fd000a000c05a872d030d025e2078097014300140014097804600e40328007012e07f475480eb09ae034c024865d03ae13dc36586951e9e00ea03cc4f1169a16cc51a85ed0e461a741a2807912cd025e003852f012d019611381fd0b62001c004806500460284002800301ba136404e80b506861c8a050c00700ca008c11380978072028400481fd0b620014081800317be152c2f6869d007601e60018f4f031d0196207852101d6089c0028bdf000609c404b8211000e02740328305081101960fe854b00af03c442f400780ca015c16e80e30016093c03c8007172d01e616e807880cb015c16e80e315fa0b3a02bc2dd0016000c2dd874b00b6169c113841900d607f406681a080ab0cc40eb87c68013326c0048bad0816107c05b400980ca015402b82df01860d94004806b09720112032c05500120b7c0618065016625b439580ef07b210fc02a8009018602cc4b681d700ae28d43e3800281df03bc62b40b3880a0b7c1ed83e301f202a405980af007221cc359406580ae015416f80c300ca007c4c0830881a70d14024400985be030c004814680af015c02acc9b020a07f420e80550442044c0698bad016d044e5d6840880ab107408281fd05be03bc5d680c304a6093c425805507ba001c32d4105881e10740828bad0741041616f841d1096084420c809d0a42030c00181f301d614bc0784103800a07f400184a7119a028452340038006) (ReplayFast.packedGroup 5 0x187c34b8011008e013a002c02100160014003803f1a06002408a84130bee018c6564019809200f454f807a802f00e400584df004e00ea008c27f000f001c02f400d802e14940068ff71346100400c82af02461d4400888cd0b9601042644011801a00643a8801702463fdc4d18401055e04b41ac836302aa111401980c50991003600b800d0036004400e835906ba0d4c7dc801f17a602ec01283c10395009600b842700b213f4051401f81ae0076213800d002e006c00e850509ba2b2400d80170126044200eca5103c6044405e85c30899004600b800d084e16e400880bd03c5006e00b8527002e0d8c00c800d04fe017400d80531591006e1b1801d001e1c2c11887070052008c11c80308033005c00d801d0032007c1b189890ac601ba00dc0251752006c0374025802e003401280670056137452885048057009400d8034804b044400dc021084e006c00b812d101200944d18ff70802003403980ad005616e42e18f3d088e02bc4858f4516f500ae00b801b025a202421380a3051203f404a809a8037149c00bc00d084e005c2e1848d094600e4253801b1d823d540e7802d001e00ac0d9803a8057281c41685b315f21f1c26a802a805b005c00d8f551d82128c415402b813e3a242a1401b802e128c2e1842700360a2406d802b00de3fdc4d18f310802067c01084c88057006c016801d084e005c2e1800d094e02b405e80cb15de05bc021401b802e00342e18427028a005c25185cb084e0114025801b050e01bc7fb802b1c0605aa015c02b005e158c05f814c80372f2c0b78ee71fee006c0178197056e04c2025c5c3009609fc5e5816f122a3b9c23080ff01ca0ab40688515023d012e17782f51dcd011600b84a7001a01145e9900115910116006804381c2005c253800d0072128c2e5803117be16cc021804f050e2424752821100a202d2021c16500c6327a015c095003200ac2138f550fa614ac2b64017957e005c4668f55019100ce09688cd13460cac326807d0065005e067804b157e013402188cd1fee04b44d1810f067e12ac1958017157e00340f2814f01c211f404a803280872afc0648cdb0089005e01080b117be025401b80170085013602580210162000c55f88cd01921d7c07584d7067e00342d580a7019e0182025cabf084e00940258cdb01923fdc0b089a280972f7c55f84270042012c4668fe7069a019c064875f1fee03ac255800d019e0254018803702120b440fe404b8b760254019804582c6003a021c003007a186433e85db0ace13ca01fc4190c4a3b040058009000603840188553082601ac27d86cb0d2202e40434005800a0382013c5af0dfe)) (q (ReplayFast.packedGroup 3 0x1d0436686470281006e073800880070acc0014009801224ca00cc00910f1005e00489388027002445b40118a4a000a005c51f000500267608002800f14ac00140059d16000e00680070006001415780a4800b001401e8011009e012401d80130071001620c84130016001c00481e501c200fc03583651a0a40040318cae8007033c0088005000e00240458005002e00740eb80190a32000a00bcb4d000e0024010803d01d6007c00b801a803f03ac01080370b5e00140eb803d10ba000a00bc049004200dc5a6803d002d00760038009000a149c0f2401b83fa037c02b4005804200dc2d780050076012451a8b4d007a) (ReplayFast.packedGroup 2 0x2000c0d3800e8003003400080130006002a000c01100060034007801700320024003807100460054000807f0b0631ac054828106ca0f945a8400380060012005c00f034e003c004800b022a00640038023002a01b2005c01b00160dec008800f023209dc11a8e71033a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28337 : (runProg 6 (evenMask 217) (s28337,get4 s28337 0) p28337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28337 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4772,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5696,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6738 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,(R Z7636 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z189,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z189,Z189⟩,⟨(R Z1207 u56 56),Z5966,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u65 Z431 65),Z5292,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1592 91),Z6206,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2596,(R Z7067 u119 119),Z2596,Z2596⟩,Z3874⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5399 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u107 Z1805 107),(R (R Z6518 u88 88) u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2958 121),Z7313,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4798 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z5731 u109 109),Z1053,Z1053⟩,⟨(R u104 Z2078 104),Z6765,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3428,(R (R Z7717 u88 88) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z289,(R Z5138 u84 84),Z289,Z289⟩,⟨(R u91 Z1381 91),(R Z6014 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6922 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3713⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5332 u26 26) u90 90) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),(R Z6277 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7112,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3983⟩,⟨⟨(R Z754 u80 80),Z5516,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 Z1857 104),Z6580,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3071,(R Z7366 u108 108),Z3071,Z3071⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),Z5777,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2162,Z6811,Z2162,Z2162⟩,⟨Z3506,Z7797,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5201 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1464,(R Z6057 u88 88),Z1464,Z1464⟩,⟨Z2435,(R Z6985 u88 88),Z2435,Z2435⟩,Z3763⟩,⟨⟨(R u16 Z557 16),(R (R Z5351 u26 26) u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1723,(R Z6400 u119 119),Z1723,Z1723⟩,⟨Z2745,Z7145,Z2745,Z2745⟩,(R Z4122 u84 84)⟩,⟨⟨(R u1 Z830 1),(R Z5590 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1922 u109 109),Z6632,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7515 u88 88),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4465⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4893,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z5858,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z6847 u28 28) u119 119),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3550⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z5254,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6114,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u121 Z2541 121),Z7044,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3824⟩,⟨⟨(R u14 Z605 14),(R (R Z5371 u26 26) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1757,(R Z6456 u28 28),Z1757,Z1757⟩,⟨(R Z2848 u56 56),(R Z7216 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4183 u84 84)⟩,⟨⟨Z909,Z5652,Z909,Z909⟩,⟨(R u104 Z1963 104),Z6715,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),(R Z7581 u88 88),(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,(R Z4636 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,Z5704,Z982,Z982⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6742,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3375,(R Z7663 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z194,(R (R (R Z5087 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5978,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2319,(R Z6890 u88 88),Z2319,Z2319⟩,Z3656⟩,⟨⟨(R u14 Z447 14),Z5299,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u91 Z1598 91),(R Z6220 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,Z7095,Z2632,Z2632⟩,Z3878⟩,⟨⟨(R u7 Z716 7),(R (R Z5404 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R (R Z6530 u88 88) u119 119),Z1820,Z1820⟩,⟨(R u121 Z2962 121),(R Z7328 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,Z5739,Z1064,Z1064⟩,⟨(R u121 Z2117 121),(R Z6775 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3452,(R Z7748 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z296,(R (R Z5167 u84 84) u109 109),Z296,Z296⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6028 u119 119),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6926,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,Z3732⟩,⟨⟨(R u107 Z523 107),(R (R Z5336 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1678 1),(R Z6292 u119 119),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2706 116),(R Z7120 u88 88),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4002⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5538,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1873,(R Z6600 u119 119),Z1873,Z1873⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7384 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5784,Z1108,Z1108⟩,⟨(R Z2185 u108 108),Z6821,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3517,(R Z7812 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5206 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1472 u30 30),Z6068,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2451 u109 109),(R (R Z6997 u28 28) u108 108),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3780⟩,⟨⟨Z574,(R (R Z5356 u26 26) u90 90),Z574,Z574⟩,⟨Z1734,(R Z6410 u28 28),Z1734,Z1734⟩,⟨(R Z2771 u119 119),(R Z7154 u108 108),(R Z2771 u119 119),(R Z2771 u119 119)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5604,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1934,(R Z6650 u119 119),Z1934,Z1934⟩,⟨(R u126 Z3206 126),(R Z7523 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5059 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z5878,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,Z3596⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5261,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1574 u27 27),Z6138,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2548 121),(R Z7052 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩,⟨⟨Z625,(R (R Z5376 u26 26) u90 90),Z625,Z625⟩,⟨Z1761,Z6472,Z1761,Z1761⟩,⟨(R u57 Z2940 57),(R Z7241 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5661,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R Z6720 u88 88),Z1977,Z1977⟩,⟨Z3320,(R Z7590 u28 28),Z3320,Z3320⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4788 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5711,Z1023,Z1023⟩,⟨(R u104 Z2069 104),Z6750,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3385,(R (R Z7689 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5114 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1368 91),(R Z5988 u88 88),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2354 62),Z6894,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3670⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5306,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6244,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z7100,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5410 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6542 u28 28),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7343 u28 28) u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z5748,Z1074,Z1074⟩,⟨Z2136,(R Z6796 u28 28),Z2136,Z2136⟩,⟨Z3472,(R (R Z7758 u28 28) u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z308 7),(R Z5188 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1427 91),Z6036,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,(R Z6955 u108 108),Z2417,Z2417⟩,Z3738⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5341 u26 26) u90 90),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u65 Z1695 65),(R Z6358 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2722,(R (R Z7127 u88 88) u119 119),Z2722,Z2722⟩,Z4011⟩,⟨⟨(R u16 Z775 16),(R Z5561 u109 109),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1894,Z6608,Z1894,Z1894⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7493,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4867,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5831 u109 109),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u107 Z2226 107),(R Z6831 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3524,(R Z7822 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z330 71),Z5234,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,Z6076,Z1487,Z1487⟩,⟨(R u104 Z2482 104),Z7016,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3787⟩,⟨⟨(R Z593 u80 80),(R (R Z5361 u26 26) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1744,Z6422,Z1744,Z1744⟩,⟨(R u62 Z2789 62),Z7179,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5615,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1948 u40 40),Z6664,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3228,(R Z7542 u108 108),Z3228,Z3228⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5067 u84 84),Z141,Z141⟩,⟨(R u71 Z1169 71),Z5942,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,Z6863,Z2260,Z2260⟩,Z3615⟩,⟨⟨(R u1 Z392 1),Z5267,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1583,Z6172,Z1583,Z1583⟩,⟨Z2560,(R Z7057 u88 88),Z2560,Z2560⟩,Z3860⟩,⟨⟨(R Z651 u109 109),(R (R Z5381 u26 26) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1771,(R Z6492 u119 119),Z1771,Z1771⟩,⟨(R u57 Z2945 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4238⟩,⟨⟨(R Z938 u27 27),Z5668,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,(R (R Z7596 u28 28) u119 119),Z3328,Z3328⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4793 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z5716,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6756,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3422,(R (R Z7708 u88 88) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5130 u84 84) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1373 91),Z6000,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2362 62),(R Z6900 u119 119),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3707⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6260,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7107 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3895⟩,⟨⟨(R u71 Z746 71),(R (R Z5417 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z6566 u28 28) u119 119),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7353 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5767 u109 109),Z1079,Z1079⟩,⟨Z2151,(R Z6805 u119 119),Z2151,Z2151⟩,⟨Z3500,Z7776,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5196 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,Z6048,Z1447,Z1447⟩,⟨(R Z2427 u43 43),(R Z6967 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3756⟩,⟨⟨Z550,(R (R Z5346 u26 26) u90 90),Z550,Z550⟩,⟨(R u65 Z1703 65),Z6380,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2740,(R (R Z7133 u28 28) u108 108),Z2740,Z2740⟩,Z4027⟩,⟨⟨(R u1 Z814 1),Z5580,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6620,Z1903,Z1903⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7500 u119 119),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5842,Z1129,Z1129⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6839 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3534,(R Z7837 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z334,Z5243,Z334,Z334⟩,⟨Z1499,Z6092,Z1499,Z1499⟩,⟨(R u57 Z2512 57),Z7037,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5366 u26 26) u90 90),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1752,(R Z6436 u108 108),Z1752,Z1752⟩,⟨Z2837,Z7202,Z2837,Z2837⟩,(R Z4171 u84 84)⟩,⟨⟨Z877,Z5634,Z877,Z877⟩,⟨(R u104 Z1952 104),(R (R Z6700 u108 108) u119 119),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z3233 u64 64),(R Z7551 u119 119),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4582⟩⟩,⟨⟨⟨Z163,(R (R (R Z5075 u26 26) u84 84) u90 90),Z163,Z163⟩,⟨Z1194,Z5958,Z1194,Z1194⟩,⟨(R Z2266 u43 43),(R Z6870 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3633⟩,⟨⟨(R u65 Z421 65),Z5276,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1588,(R Z6192 u88 88),Z1588,Z1588⟩,⟨Z2585,Z7061,Z2585,Z2585⟩,Z3864⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1790 u43 43),(R Z6502 u88 88),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2950 121),Z7275,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u91 Z954 91),(R Z5685 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6732,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3351,Z7612,Z3351,Z3351⟩,(R Z4766 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5697,Z971,Z971⟩,⟨(R u104 Z2058 104),Z6739,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3359,(R (R Z7639 u88 88) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z5968,Z1235,Z1235⟩,⟨Z2313,Z6887,Z2313,Z2313⟩,Z3647⟩,⟨⟨Z436,Z5294,Z436,Z436⟩,⟨Z1594,Z6208,Z1594,Z1594⟩,⟨(R u116 Z2602 116),(R Z7085 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3875⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5401 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u107 Z1808 107),(R (R Z6520 u88 88) u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2959 121),(R Z7316 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,Z5732,Z1054,Z1054⟩,⟨Z2083,(R Z6769 u28 28),Z2083,Z2083⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z292,(R Z5142 u84 84),Z292,Z292⟩,⟨(R u91 Z1384 91),(R Z6016 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2386 126),Z6923,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3715⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5333 u26 26) u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u1 Z1672 1),(R Z6278 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2700 116),(R Z7114 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z5517,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u116 Z1860 116),(R Z6586 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7370,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4305 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4851 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),Z5778,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,(R Z6814 u108 108),Z2171,Z2171⟩,⟨Z3509,(R Z7799 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5202 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1469 u30 30),(R Z6058 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,(R (R Z6988 u88 88) u108 108),Z2437,Z2437⟩,Z3775⟩,⟨⟨(R u16 Z559 16),(R (R Z5352 u26 26) u90 90),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1724,Z6404,Z1724,Z1724⟩,⟨(R (R Z2766 u118 118) u119 119),Z7146,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5591,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u109 109),(R Z6638 u108 108),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 Z3198 126),(R Z7516 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4467⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5859,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z6848,Z2253,Z2253⟩,Z3589⟩,⟨⟨(R u7 Z340 7),Z5256,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,Z6116,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7045,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3825⟩,⟨⟨(R u14 Z606 14),(R (R Z5372 u26 26) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1758,Z6460,Z1758,Z1758⟩,⟨(R Z2850 u56 56),(R Z7217 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5653,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),Z6717,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7584 u88 88) u108 108),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩,(R Z4647 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4785 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5707,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6744 u108 108),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3378,Z7667,Z3378,Z3378⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5107 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5980,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2320,(R Z6891 u28 28),Z2320,Z2320⟩,Z3658⟩,⟨⟨(R u14 Z453 14),Z5301,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1603,Z6224,Z1603,Z1603⟩,⟨(R Z2634 u52 52),(R Z7096 u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3879⟩,⟨⟨(R u7 Z719 7),(R (R Z5406 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R (R Z6532 u88 88) u119 119),Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z7331 u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z5741,Z1070,Z1070⟩,⟨(R u121 Z2119 121),(R Z6778 u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3458,(R (R Z7750 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z5168 u84 84) u109 109),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6030,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2401,(R Z6928 u108 108),Z2401,Z2401⟩,Z3733⟩,⟨⟨(R u91 Z525 91),(R (R Z5338 u26 26) u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7121 u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z4004⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5545,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1879,Z6602,Z1879,Z1879⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z7394 u108 108) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,Z5785,Z1110,Z1110⟩,⟨(R Z2186 u108 108),Z6822,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3519,(R (R Z7814 u108 108) u119 119),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5207 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1476,Z6070,Z1476,Z1476⟩,⟨Z2454,Z7002,Z2454,Z2454⟩,Z3782⟩,⟨⟨Z575,(R (R Z5357 u26 26) u90 90),Z575,Z575⟩,⟨Z1735,(R Z6412 u28 28),Z1735,Z1735⟩,⟨(R u62 Z2777 62),(R Z7159 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4134 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1943,(R Z6652 u119 119),Z1943,Z1943⟩,⟨(R u126 Z3209 126),(R Z7524 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5063 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5898,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R Z6859 u108 108),Z2257,Z2257⟩,Z3610⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5262,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1577,Z6144,Z1577,Z1577⟩,⟨(R u121 Z2550 121),Z7054,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5377 u26 26) u90 90),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1762,(R Z6478 u108 108),Z1762,Z1762⟩,⟨(R u57 Z2941 57),(R (R Z7244 u88 88) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4207⟩,⟨⟨(R Z915 u90 90),Z5662,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R Z6721 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7591 u28 28),Z3322,Z3322⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4789 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z5712,Z1032,Z1032⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6751,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3386,(R (R Z7690 u28 28) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5119 u84 84) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1369 91),(R Z5990 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2356 62),Z6895,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3672⟩,⟨⟨(R Z488 u78 78),Z5308,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1633,Z6248,Z1633,Z1633⟩,⟨(R u116 Z2649 116),Z7101,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3883⟩,⟨⟨(R u7 Z725 7),(R (R Z5411 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6544 u28 28),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7346 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4838,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,Z5752,Z1075,Z1075⟩,⟨Z2140,Z6798,Z2140,Z2140⟩,⟨Z3489,(R (R (R Z7765 u28 28) u108 108) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z314 7),(R Z5189 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1430 91),Z6038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2423 u43 43),Z6959,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3739⟩,⟨⟨Z546,(R (R Z5342 u26 26) u90 90),Z546,Z546⟩,⟨(R u65 Z1698 65),(R Z6360 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,(R Z7128 u28 28),Z2723,Z2723⟩,(R Z4018 u109 109)⟩,⟨⟨(R u16 Z777 16),(R Z5562 u109 109),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1895,(R Z6614 u108 108),Z1895,Z1895⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7494,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4405⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4881 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5833 u109 109),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u107 Z2228 107),(R Z6832 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3525,(R Z7827 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z331 71),Z5236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1495,Z6080,Z1495,Z1495⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7018 u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3789⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5362 u26 26) u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1746,Z6424,Z1746,Z1746⟩,⟨(R u62 Z2790 62),Z7181,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5630 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1949,(R Z6672 u119 119),Z1949,Z1949⟩,⟨Z3229,Z7546,Z3229,Z3229⟩,Z4528⟩⟩,⟨⟨⟨Z160,(R Z5068 u84 84),Z160,Z160⟩,⟨(R u71 Z1172 71),(R Z5950 u119 119),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R Z6865 u108 108),Z2261,Z2261⟩,Z3619⟩,⟨⟨(R u1 Z398 1),Z5270,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1584 91),Z6180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2581 u52 52),(R Z7058 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3861⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1787 u43 43),(R (R Z6494 u28 28) u88 88),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2946 57),Z7265,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩,⟨⟨Z940,Z5670,Z940,Z940⟩,⟨(R u7 Z1996 7),(R Z6727 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,(R Z7601 u108 108),Z3333,Z3333⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4794 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5725 u109 109),Z1046,Z1046⟩,⟨(R u104 Z2074 104),Z6757,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3424,(R Z7712 u88 88),Z3424,Z3424⟩⟩,⟨⟨Z247,(R Z5132 u84 84),Z247,Z247⟩,⟨(R u91 Z1375 91),Z6004,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6910,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3708⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6264,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2694 116),(R Z7108 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z748 71),Z5510,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1851 104),(R (R Z6568 u28 28) u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3019 57),(R (R Z7358 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,Z5768,Z1080,Z1080⟩,⟨Z2157,(R Z6807 u88 88),Z2157,Z2157⟩,⟨Z3501,(R Z7778 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5197 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1458,Z6050,Z1458,Z1458⟩,⟨(R u107 Z2432 107),Z6975,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3759⟩,⟨⟨(R u16 Z551 16),(R (R Z5347 u26 26) u90 90),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1704 65),(R Z6386 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2741,Z7138,Z2741,Z2741⟩,Z4030⟩,⟨⟨(R u1 Z817 1),Z5583,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u109 109),(R Z6626 u119 119),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7508 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z5846,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6840 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3545,(R (R Z7839 u108 108) u119 119),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z335 7),Z5246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1530 126),(R Z6100 u119 119),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),Z7040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5367 u26 26) u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1753,Z6440,Z1753,Z1753⟩,⟨Z2839,(R Z7204 u88 88),Z2839,Z2839⟩,(R Z4174 u84 84)⟩,⟨⟨Z887,Z5636,Z887,Z887⟩,⟨(R u104 Z1954 104),(R Z6708 u119 119),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3234 u64 64),(R (R Z7563 u108 108) u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4587⟩⟩,⟨⟨⟨Z164,(R (R (R Z5076 u26 26) u84 84) u90 90),Z164,Z164⟩,⟨Z1203,Z5960,Z1203,Z1203⟩,⟨(R Z2267 u43 43),(R Z6878 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3635⟩,⟨⟨(R u65 Z422 65),(R Z5285 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1589,(R Z6196 u28 28),Z1589,Z1589⟩,⟨(R Z2586 u52 52),Z7062,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3866⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R Z1791 u43 43),(R Z6506 u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2951 121),Z7307,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z956,(R Z5686 u109 109),Z956,Z956⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6735,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3352,(R Z7614 u108 108),Z3352,Z3352⟩,(R Z4767 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4777,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z5701,Z973,Z973⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6740,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3372,(R Z7645 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 Z1253 57),Z5974,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2316,Z6888,Z2316,Z2316⟩,Z3649⟩,⟨⟨Z440,Z5296,Z440,Z440⟩,⟨Z1595,Z6212,Z1595,Z1595⟩,⟨(R Z2611 u118 118),Z7087,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3876⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5402 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1814,(R Z6522 u88 88),Z1814,Z1814⟩,⟨(R u121 Z2960 121),(R Z7322 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4818 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,Z5734,Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z6770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3443,(R (R Z7744 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z294 u78 78),(R Z5146 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6020,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u126 Z2388 126),Z6924,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3725⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5334 u26 26) u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u1 Z1674 1),(R Z6280 u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7118 u28 28) u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z3988 u26 26) u90 90)⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5520,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6588 u108 108),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7377,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4857,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),Z5781,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2180,(R Z6817 u119 119),Z2180,Z2180⟩,⟨Z3512,Z7800,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5203 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1470 u30 30),(R Z6060 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2444 107),(R Z6993 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3776⟩,⟨⟨Z561,(R (R Z5353 u26 26) u90 90),Z561,Z561⟩,⟨Z1726,(R Z6406 u88 88),Z1726,Z1726⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z7148 u108 108),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5596,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z6642,Z1924,Z1924⟩,⟨(R u126 Z3199 126),(R (R Z7518 u88 88) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5862,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6849,Z2254,Z2254⟩,Z3591⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z5257,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1556,(R Z6130 u28 28),Z1556,Z1556⟩,⟨(R u121 Z2544 121),Z7047,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1759,Z6464,Z1759,Z1759⟩,⟨(R u57 Z2938 57),(R Z7223 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4187 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5655 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1968,Z6718,Z1968,Z1968⟩,⟨Z3318,(R Z7588 u28 28),Z3318,Z3318⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4786 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5709 u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z2067 104),(R Z6747 u119 119),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3382,(R Z7669 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5110 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5984,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,Z6892,Z2348,Z2348⟩,Z3663⟩,⟨⟨Z470,Z5302,Z470,Z470⟩,⟨Z1606,(R Z6232 u119 119),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z7097 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R (R Z5407 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z6536 u28 28),Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u123 123),Z7336,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4834,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,Z5742,Z1072,Z1072⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6794,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3469,(R Z7751 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5170 u84 84) u109 109),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6032,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2404,(R Z6949 u28 28),Z2404,Z2404⟩,Z3735⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5339 u26 26) u90 90),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u65 Z1692 65),Z6352,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7122 u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4006⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5559 u109 109),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1885,Z6604,Z1885,Z1885⟩,⟨Z3124,(R Z7490 u88 88),Z3124,Z3124⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5788,Z1119,Z1119⟩,⟨Z2187,(R Z6825 u108 108),Z2187,Z2187⟩,⟨Z3521,(R Z7819 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z328 71),Z5222,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1481,Z6072,Z1481,Z1481⟩,⟨(R u16 Z2461 16),(R Z7005 u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3783⟩,⟨⟨Z580,(R (R Z5358 u26 26) u90 90),Z580,Z580⟩,⟨Z1740,Z6416,Z1740,Z1740⟩,⟨(R u62 Z2780 62),(R Z7162 u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5610,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u40 40),(R Z6658 u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7530 u28 28) u119 119),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4511⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5065 u84 84) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5918,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,Z6860,Z2258,Z2258⟩,Z3611⟩,⟨⟨Z387,Z5264,Z387,Z387⟩,⟨(R Z1579 u27 27),(R Z6154 u108 108),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2551 121),Z7055,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3858⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5378 u26 26) u90 90),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1764,(R Z6480 u108 108),Z1764,Z1764⟩,⟨(R u57 Z2942 57),(R Z7249 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4215⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5664 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R (R Z7593 u28 28) u108 108),Z3323,Z3323⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4791 u26 26) u90 90) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,Z5713,Z1038,Z1038⟩,⟨(R u104 Z2071 104),(R Z6753 u88 88),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3388,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5127 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1370 91),(R Z5992 u28 28),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6897 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3675⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5309,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6252 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2655,(R Z7103 u108 108),Z2655,Z2655⟩,Z3885⟩,⟨⟨(R u71 Z742 71),(R (R Z5413 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1845 104),(R (R Z6554 u28 28) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7349 u88 88) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4285 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z4839,Z35,Z35⟩,⟨Z1076,(R Z5761 u109 109),Z1076,Z1076⟩,⟨Z2145,Z6799,Z2145,Z2145⟩,⟨Z3491,Z7769,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5194 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1439,Z6040,Z1439,Z1439⟩,⟨Z2425,(R Z6961 u28 28),Z2425,Z2425⟩,Z3741⟩,⟨⟨(R u16 Z547 16),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1700 65),(R Z6362 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2729,(R Z7129 u28 28),Z2729,Z2729⟩,Z4022⟩,⟨⟨(R u16 Z783 16),(R Z5565 u109 109),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1897,(R Z6616 u108 108),Z1897,Z1897⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7495,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4882 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),(R Z5834 u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2230 107),(R (R Z6835 u88 88) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3528,(R (R Z7829 u108 108) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z332 71),Z5237,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1496,(R Z6086 u108 108),Z1496,Z1496⟩,⟨Z2507,(R Z7023 u108 108),Z2507,Z2507⟩,Z3801⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5363 u26 26) u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1749,Z6428,Z1749,Z1749⟩,⟨(R u62 Z2792 62),(R Z7184 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4162 u84 84)⟩,⟨⟨Z859,(R Z5631 u109 109),Z859,Z859⟩,⟨(R Z1950 u40 40),(R Z6690 u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3231,(R Z7548 u108 108),Z3231,Z3231⟩,Z4562⟩⟩,⟨⟨⟨Z161,(R Z5069 u84 84),Z161,Z161⟩,⟨(R (R Z1177 u88 88) u119 119),Z5954,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2262,Z6866,Z2262,Z2262⟩,Z3620⟩,⟨⟨(R u65 Z415 65),Z5273,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1585 91),Z6184,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2582 u52 52),Z7059,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3862⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1788,(R (R Z6496 u28 28) u88 88),Z1788,Z1788⟩,⟨(R u57 Z2947 57),(R Z7268 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4251⟩,⟨⟨(R Z942 u27 27),Z5671,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1997 7),(R Z6730 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3337,Z7605,Z3337,Z3337⟩,(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4795 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z5728 u109 109),Z1047,Z1047⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6760 u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3425,(R (R Z7714 u88 88) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z267 14),(R Z5134 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u91 Z1378 91),Z6006,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2365 62),(R Z6913 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3710⟩,⟨⟨Z493,(R (R Z5329 u26 26) u90 90),Z493,Z493⟩,⟨Z1659,Z6268,Z1659,Z1659⟩,⟨(R u116 Z2695 116),Z7110,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5513 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1854 116),Z6572,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3020 57),Z7362,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5772,Z1082,Z1082⟩,⟨Z2159,(R Z6808 u28 28),Z2159,Z2159⟩,⟨Z3503,Z7779,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5198 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1459,Z6052,Z1459,Z1459⟩,⟨(R u107 Z2433 107),Z6976,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3760⟩,⟨⟨(R u16 Z553 16),(R (R Z5348 u26 26) u90 90),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1706,Z6390,Z1706,Z1706⟩,⟨Z2743,Z7139,Z2743,Z2743⟩,Z4042⟩,⟨⟨(R u1 Z823 1),Z5586,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R Z6628 u119 119),Z1920,Z1920⟩,⟨(R u62 Z3181 62),(R (R Z7512 u28 28) u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4887,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5852,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6841 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3546⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z5247,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u126 Z1535 126),Z6104,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),Z7041,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3818⟩,⟨⟨Z599,(R (R Z5368 u26 26) u90 90),Z599,Z599⟩,⟨Z1755,(R Z6448 u119 119),Z1755,Z1755⟩,⟨Z2842,Z7207,Z2842,Z2842⟩,(R Z4176 u84 84)⟩,⟨⟨(R Z889 u26 26),Z5637,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1959,Z6713,Z1959,Z1959⟩,⟨(R Z3235 u64 64),(R Z7568 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4588⟩⟩,⟨⟨⟨Z166,(R (R (R Z5077 u26 26) u84 84) u90 90),Z166,Z166⟩,⟨(R Z1205 u56 56),Z5962,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2304,(R (R Z6880 u108 108) u119 119),Z2304,Z2304⟩,Z3641⟩,⟨⟨(R u65 Z424 65),(R Z5287 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1590 91),Z6200,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2589 116),(R Z7064 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3868⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5397 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u107 Z1793 107),(R Z6508 u88 88),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2952 121),(R Z7309 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u91 Z958 91),Z5691,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2016 71),Z6736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z7615,Z3353,Z3353⟩,(R (R Z4768 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,Z5703,Z976,Z976⟩,⟨(R u104 Z2061 104),Z6741,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3373,Z7660,Z3373,Z3373⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5976,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2318,Z6889,Z2318,Z2318⟩,Z3651⟩,⟨⟨(R u14 Z441 14),Z5297,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u91 Z1597 91),(R Z6218 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,(R Z7091 u108 108),Z2613,Z2613⟩,Z3877⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5403 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1818,(R Z6524 u88 88),Z1818,Z1818⟩,⟨(R u121 Z2961 121),Z7325,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4822,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,Z5736,Z1058,Z1058⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3451,(R (R Z7747 u28 28) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R Z295 u78 78),(R Z5151 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6026 u119 119),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u126 Z2391 126),Z6925,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3729⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5335 u26 26) u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u1 Z1677 1),Z6284,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7119 u88 88),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3994⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5536,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1871,Z6592,Z1871,Z1871⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7379 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4860 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5782,Z1107,Z1107⟩,⟨(R Z2183 u108 108),(R Z6818 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3515,(R Z7802 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5204 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1471 u30 30),(R Z6062 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2446 107),(R Z6994 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3778⟩,⟨⟨(R u16 Z564 16),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1729,(R Z6408 u88 88),Z1729,Z1729⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z7151 u119 119),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5601,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6644,Z1931,Z1931⟩,⟨(R u126 Z3205 126),(R (R Z7521 u88 88) u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5871,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z6852 u108 108),Z2255,Z2255⟩,Z3595⟩,⟨⟨(R u71 Z361 71),Z5258,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,(R Z6132 u28 28),Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z7049 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨Z615,(R (R Z5375 u26 26) u90 90),Z615,Z615⟩,⟨Z1760,Z6468,Z1760,Z1760⟩,⟨(R u57 Z2939 57),(R (R Z7238 u28 28) u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5659,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1975 u118 118),Z6719,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3319,(R Z7589 u28 28),Z3319,Z3319⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4787 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5710,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6748,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3384,(R Z7672 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5111 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5986 u88 88),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),Z6893,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3668⟩,⟨⟨Z481,Z5305,Z481,Z481⟩,⟨(R u16 Z1614 16),Z6240,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2642 116),Z7099,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R (R Z5408 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R Z6538 u28 28),Z1833,Z1833⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7339 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4836,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,Z5746,Z1073,Z1073⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6795 u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3471,(R (R Z7753 u28 28) u119 119),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5171 u84 84) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1426 91),Z6034,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,Z6951,Z2415,Z2415⟩,Z3737⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5340 u26 26) u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u65 Z1694 65),Z6356,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,(R (R Z7124 u88 88) u108 108),Z2719,Z2719⟩,Z4010⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5560 u109 109),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1888,Z6606,Z1888,Z1888⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5828 u109 109),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2188 u108 108),(R (R Z6829 u28 28) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3522,Z7820,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z329 71),Z5231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1484,Z6074,Z1484,Z1484⟩,⟨(R (R Z2475 u40 40) u64 64),Z7009,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3784⟩,⟨⟨Z586,(R (R Z5359 u26 26) u90 90),Z586,Z586⟩,⟨Z1743,Z6420,Z1743,Z1743⟩,⟨(R u62 Z2781 62),(R (R Z7169 u108 108) u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5611,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1946 u40 40),(R Z6660 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3211,Z7539,Z3211,Z3211⟩,Z4512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5930,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z6862 u119 119),Z2259,Z2259⟩,Z3613⟩,⟨⟨(R u1 Z389 1),Z5266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1580 91),(R Z6168 u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2556,Z7056,Z2556,Z2556⟩,Z3859⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5380 u26 26) u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1765,Z6484,Z1765,Z1765⟩,⟨(R u57 Z2943 57),(R Z7250 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4227⟩,⟨⟨Z917,Z5665,Z917,Z917⟩,⟨(R u7 Z1993 7),Z6724,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4792 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,Z5715,Z1041,Z1041⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6754 u28 28),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3390,(R Z7705 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1372 91),Z5996,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2360 62),Z6898,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3677⟩,⟨⟨(R Z490 u90 90),Z5312,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6256 u28 28),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z7106 u119 119),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3886⟩,⟨⟨(R u71 Z745 71),(R (R Z5414 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1847 116),(R Z6560 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7352 u88 88) u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4841 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5766 u109 109),Z1077,Z1077⟩,⟨Z2149,(R Z6802 u108 108),Z2149,Z2149⟩,⟨Z3498,(R Z7772 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5195 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6046,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),Z6964,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3754⟩,⟨⟨Z548,(R (R Z5345 u26 26) u90 90),Z548,Z548⟩,⟨(R u65 Z1701 65),(R Z6364 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z7131 u28 28),Z2735,Z2735⟩,Z4024⟩,⟨⟨Z811,Z5573,Z811,Z811⟩,⟨Z1900,Z6618,Z1900,Z1900⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7497 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5837 u109 109),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u107 Z2233 107),(R (R Z6838 u88 88) u119 119),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3531,(R Z7831 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z333 71),Z5240,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1498,Z6090,Z1498,Z1498⟩,⟨(R u57 Z2509 57),(R (R Z7033 u108 108) u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5365 u26 26) u90 90) u109 109),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1750,(R Z6434 u108 108),Z1750,Z1750⟩,⟨Z2836,(R Z7187 u119 119),Z2836,Z2836⟩,(R Z4170 u84 84)⟩,⟨⟨Z864,Z5632,Z864,Z864⟩,⟨(R u104 Z1951 104),(R (R Z6698 u108 108) u119 119),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3232 u64 64),Z7549,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4567⟩⟩,⟨⟨⟨Z162,(R Z5072 u84 84),Z162,Z162⟩,⟨Z1193,Z5956,Z1193,Z1193⟩,⟨(R Z2264 u43 43),(R Z6868 u119 119),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3632⟩,⟨⟨(R u65 Z418 65),Z5275,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1586 91),Z6188,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2584 u52 52),Z7060,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3863⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R (R Z5393 u26 26) u90 90) u109 109),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R Z1789 u43 43),(R Z6500 u88 88),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2948 57),(R Z7274 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4252⟩,⟨⟨(R Z943 u27 27),(R Z5680 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6731,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3341,(R Z7608 u108 108),Z3341,Z3341⟩,(R Z4764 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4797 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5730 u109 109),Z1049,Z1049⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6763 u119 119),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3427,(R Z7715 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z270,(R Z5136 u84 84),Z270,Z270⟩,⟨(R u91 Z1379 91),Z6008,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6918,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3712⟩,⟨⟨(R Z514 u27 27),(R (R Z5330 u26 26) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1663 1),Z6272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7111,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z3979 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5514,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6576,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u57 Z3029 57),Z7363,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5773,Z1088,Z1088⟩,⟨Z2161,Z6810,Z2161,Z2161⟩,⟨Z3505,(R Z7781 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,Z6056,Z1461,Z1461⟩,⟨(R u107 Z2434 107),(R Z6978 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3762⟩,⟨⟨Z555,(R (R Z5350 u26 26) u90 90),Z555,Z555⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,⟨Z2744,(R Z7141 u108 108),Z2744,Z2744⟩,(R Z4121 u84 84)⟩,⟨⟨(R u1 Z828 1),Z5588,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1921 u109 109),Z6630,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u62 Z3191 62),(R Z7514 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4462⟩⟩,⟨⟨⟨Z88,Z4888,Z88,Z88⟩,⟨(R u7 Z1137 7),Z5856,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z6844 u28 28) u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3547⟩,⟨⟨(R u7 Z337 7),Z5248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),Z6108,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),(R Z7043 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3823⟩,⟨⟨(R u14 Z602 14),(R (R Z5369 u26 26) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1756,(R Z6452 u88 88),Z1756,Z1756⟩,⟨Z2843,(R Z7211 u108 108),Z2843,Z2843⟩,(R Z4182 u84 84)⟩,⟨⟨Z897,Z5648,Z897,Z897⟩,⟨(R u104 Z1961 104),Z6714,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R Z7578 u28 28) u88 88),(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R (R Z3258 u119 119) u123 123) u128 128)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1206 u56 56),Z5964,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2306,Z6884,Z2306,Z2306⟩,Z3642⟩,⟨⟨(R u65 Z430 65),(R Z5291 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1591 91),Z6202,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2590 116),Z7065,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3873⟩,⟨⟨Z705,(R (R Z5398 u26 26) u90 90),Z705,Z705⟩,⟨(R u107 Z1799 107),(R Z6512 u88 88),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2953 121),(R Z7310 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u91 Z961 91),Z5692,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2018 71),(R Z6737 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7617 u119 119),Z3355,Z3355⟩,Z4771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28337 ok28337)
