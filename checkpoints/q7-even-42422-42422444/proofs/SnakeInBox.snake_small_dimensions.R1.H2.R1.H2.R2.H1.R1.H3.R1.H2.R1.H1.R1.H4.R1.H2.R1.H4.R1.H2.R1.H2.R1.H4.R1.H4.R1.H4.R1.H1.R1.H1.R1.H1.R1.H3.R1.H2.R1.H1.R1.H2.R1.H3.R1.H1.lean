import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 16107044916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 8855464078357723643962) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 666607518621007880) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1188963496839159814) (lf 94565113888779) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745452199) (lf 15301689444) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 1035944470984310868) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 7453376399873705295892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076770979996205891734) (lf 1103478675124649996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 108863999754272) (lf 3227927) (lf 3227927))) (node (node (lf 10335977612) (lf 100064014286872) (lf 10335977612) (lf 10335977612)) (node (lf 15235326147) (lf 1035951066443415604) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103486373450989606) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 855785096081817648) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335429) (lf 123154362794008) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 8265105220901695832128) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058031) (lf 972878683709308936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797121270329483274) (lf 126452897726516) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 106114751766673) (lf 954857684640104492) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 7305649325995941199894) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182836929063844724740) (lf 125352782102539) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104466155454634) (lf 954863182198259764) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622509781) (lf 1103489670777962516) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 7969759141945038684196) (lf 3309861) (lf 3309861))) (node (node (lf 10671579287) (lf 1117004865827602456) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 131949851967540) (lf 13758931139) (lf 13758931139)) (node (lf 1603338648727093284) (lf 1103492971191943216) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211615) (lf 1071961177267748926) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 12885426183) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 131954281152576) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8265096220299510841420) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 7305658327697637818380) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 7084387488397454164012) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 1080989263351119972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 101165136936982) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 14227767320) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216672815) (lf 102263037575220) (lf 69823216672815) (lf 69823216672815)) (node (lf 14899822746) (lf 1103492969715548186) (lf 14899822746) (lf 14899822746)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 3422855203) (lf 1080987063388209176) (lf 3422855203) (lf 3422855203)) (node (lf 12027736550504384708614) (lf 9150548930943806783542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563847118798886) (lf 1103503967247908926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 118759604682840) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 1106026) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 131955623329876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292496) (lf 1117004866230616140) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007267) (lf 7674521155976508391444) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 105560230330379) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 9150449846254446313516) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1103473177297993736) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 972859989864153110) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421454868) (lf 1080958476085461016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1581121) (lf 1117004865827602484) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 1103473179177041956) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227973) (lf 7969930279830390702118) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 9150449853951027707962) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642341) (lf 1103500669518282826) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359091) (lf 8781587036667273412678) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 1105944) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 105565330604086) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 1116994970223198266) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 7969669054559328321544) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 15435907174) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7969930269934786052116) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 1117010364392734806) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 1035922479409578028) (lf 16644513974) (lf 16644513974)) (node (lf 53332287348821) (lf 1103492968776024076) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522841) (lf 909835981346619424) (lf 3522841) (lf 3522841))) (node (node (lf 1212556) (lf 1026922976333217816) (lf 1212556) (lf 1212556)) (node (lf 14161633475) (lf 123153758814260) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1103496269055787046) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 101166881767472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 9329000472) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062962225558880396) (lf 9150548936441364922432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436039342) (lf 7969849198544423469064) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552868493) (lf 136347495333899) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 1035922479140732972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369429) (lf 9150612004428334268512) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 7674593214670058078230) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 116558232961156) (lf 136348770959466) (lf 116558232961156) (lf 116558232961156)) (node (lf 532539) (lf 1035927976698888244) (lf 532539) (lf 532539)) (node (lf 136904298930391) (lf 134700240994326) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 936849888569327652) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 1035944469373550616) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 9150422830154240180278) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820260036) (lf 134701986414640) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342687) (lf 936857586492899398) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 117661435084876) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 954875279644983372) (lf 16040730831) (lf 16040730831)) (node (lf 132507124990128) (lf 891813890684928012) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302667) (lf 1035930177937129530) (lf 1302667) (lf 1302667)) (node (lf 3557072917) (lf 8486340038001930223660) (lf 3557072917) (lf 3557072917)) (node (lf 48934106587207) (lf 126452293779558) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 7453376400973216923670) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851398) (lf 15435874328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691405495) (lf 1008911876090232884) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701903) (lf 134701583253536) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522869) (lf 891813892429758502) (lf 3522869) (lf 3522869))) (node (node (lf 6644097059) (lf 1080989262411497496) (lf 6644097059) (lf 6644097059)) (node (lf 14430101703) (lf 8855464076158700388406) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941383) (lf 1103496271069052996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 7674737351848366751806) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 8855401042256591503444) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 101165002129428) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 105562176995392) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 918828889097732140) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1103489669972656136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 7453250302382673575962) (lf 3326221) (lf 3326221))) (node (node (lf 1270031589404983306) (lf 102258474123288) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115624272048) (lf 1026937269984591924) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332689952801) (lf 1103486373316771876) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 7969786166841337839658) (lf 3227975) (lf 3227975))) (node (node (lf 10773132750418740527108) (lf 136350985551916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114362498449544) (lf 918836585679126586) (lf 114362498449544) (lf 114362498449544)) (node (lf 61030076801067) (lf 134704133898320) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 8781650087062056714310) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 9328558104) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 123157516910646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 918839885556187200) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 972852292208558088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 100064618266676) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 16107044970) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151171) (lf 8855446079352376918102) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 8781623037976501747732) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 123152416636939) (lf 14161191059) (lf 14161191059)) (node (lf 4228341811) (lf 1080958476085968940) (lf 4228341811) (lf 4228341811)) (node (lf 53332287348761) (lf 134699570495500) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 114356189265952) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 1026926274868150296) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 125352782102580) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 1103478677137915946) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 8781541988576371720240) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 9060728856) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 12483280954) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 1026926276613275712) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 972852293282758664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046280383705464964) (lf 837769595309211702) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880016) (lf 94566456131628) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12544182333624451366932) (lf 9150666047623862812768) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905573990584) (lf 7674611229068567592982) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 30238650343447) (lf 136347898544139) (lf 30238650343447) (lf 30238650343447)) (node (lf 532525) (lf 864793387331960884) (lf 532525) (lf 532525)) (node (lf 16711885013) (lf 134702523662358) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 7453376408669798318116) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 1008923970718318616) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 8486367065097252634678) (lf 14295801989) (lf 14295801989)) (node (lf 1099008066820014244) (lf 134703731900490) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490145) (lf 1071965575314260038) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 131955086458956) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1026932872340865100) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 7453376395475658784780) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1116994971229945914) (lf 1433735) (lf 1433735)) (node (lf 11437260579116744491030) (lf 7527136367765052981292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 47834326425623) (lf 1117024657037197418) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 8781541974282720559126) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 1032216) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 1080969471201902644) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932668928030) (lf 134703328296992) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211583) (lf 999900283486847014) (lf 3211583) (lf 3211583))) (node (node (lf 12013838499) (lf 136347898544152) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 100064014712886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846502) (lf 1103512763743715396) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 972881980096708670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 94567328546860) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 14362329174) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 8486511196778003169364) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 828752501322055700) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1008922871206674439) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 8265096202707324796972) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1103500665089097736) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 7453376403172240179226) (lf 3260687) (lf 3260687))) (node (node (lf 12550660251) (lf 117653515960344) (lf 12550660251) (lf 12550660251)) (node (lf 12953518256) (lf 116556688949300) (lf 12953518256) (lf 12953518256)) (node (lf 1585320401054597152) (lf 1103496268921569316) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162443) (lf 101166479114282) (lf 3162443) (lf 3162443))) (node (node (lf 94569074278532) (lf 12885426228) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9150539925943575281722) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 1103512765085892696) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3449251) (lf 8781623067663315697738) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176487448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 954868681233039424) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 7969732104954111623176) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 117657073008692) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 819749693805723692) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916739) (lf 9150611998930776129622) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 972859988789952534) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 123153758814219) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 1080958477025542188) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865689) (lf 1103472078591655956) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 828753601907441700) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 105561572507672) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 131948912394292) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731139018789) (lf 134702523875376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178841) (lf 891817192172601406) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 1105972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 105561572851776) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138960) (lf 7969669056758351577100) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 1035953267077333092) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640414) (lf 7969786155846221561878) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546404981246148614) (lf 12214255640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244527) (lf 1008908577555300404) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967005339) (lf 134700241584150) (lf 14967005339) (lf 14967005339)) (node (lf 3178801) (lf 7969930278730879074340) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919787536) (lf 1117010363385823256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172895966150788) (lf 8855355989767643299894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 16443179112) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 972891881070067792) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 123159530176596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1035940072937799756) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7969903243938975268876) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 963875882433953856) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 8412580083304722071596) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511405016791359471638) (lf 1103463281693196296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 7969930271034297679894) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 918828887084204056) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144299327646) (lf 963882476215304244) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321375) (lf 134704670638112) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 14564335815) (lf 7822284280641524072506) (lf 14564335815) (lf 14564335815)) (node (lf 9076870067985174806694) (lf 1103503967784779846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 7969903275824812474438) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9739988966106397196292) (lf 1008900883591462956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 1008922873220038740) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007253) (lf 7969741118750436147220) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 1080980466318344203) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 8855401020266358947884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1103466580496564236) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 972867685371379744) (lf 3227925) (lf 3227925))) (node (node (lf 1532059) (lf 131948911951896) (lf 1532059) (lf 1532059)) (node (lf 5033746499) (lf 1080981565829988404) (lf 5033746499) (lf 5033746499)) (node (lf 15101313232) (lf 1103512761596231716) (lf 15101313232) (lf 15101313232)) (node (lf 3375437) (lf 7969885246033140170794) (lf 3375437) (lf 3375437))) (node (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 9150548933142830039098) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 666607513789169672) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 999917871512141912) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 16643981364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 9150611983537613340730) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 675614713043927048) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 1080958476085461003) (lf 9731907717) (lf 9731907717)) (node (lf 12819226795) (lf 131956697071716) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 1080980466318524500) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 7674737328758622568468) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1035945571099918422) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 1008900882987483180) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061472918) (lf 134702523580428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 118759604551712) (lf 3277079) (lf 3277079))) (node (node (lf 1261716) (lf 864793387331960856) (lf 1261716) (lf 1261716)) (node (lf 13624729795) (lf 123152416636980) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 891813893100847152) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597573) (lf 126452897726488) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 117660227125306) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 8412679173491640680512) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 999900281473581064) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112709673787525) (lf 9060565044) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607917) (lf 963864884029063212) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 1080981566769725526) (lf 1728707) (lf 1728707)) (node (lf 206716307161176) (lf 7674584207470803320854) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981044251920580612) (lf 131948912394251) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104466155454618) (lf 963870381587218484) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564384981) (lf 1103496267847827476) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 7969786163542802956324) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 963886874261880856) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 136347898544180) (lf 14295802051) (lf 14295802051)) (node (lf 130307497681093) (lf 1103496269726875696) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244383) (lf 936856486981271620) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (node (lf 3288702989) (lf 136352327729216) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 954875278302806092) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 7305676342096147333132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302673) (lf 1008908580172857402) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 7527109346167288709164) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 1117018060370149476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7969849206241004863510) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 14362001432) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672799) (lf 918839882200645684) (lf 69823216672799) (lf 69823216672799)) (node (lf 14094516378) (lf 134700510019610) (lf 14094516378) (lf 14094516378)) (node (lf 3277107) (lf 7305703377987562766374) (lf 3277107) (lf 3277107))) (node (node (lf 6644080675) (lf 1117015860944044056) (lf 6644080675) (lf 6644080675)) (node (lf 12027736550504854511622) (lf 8412724203990356328502) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526599) (lf 134702925938750) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 1071975470918910040) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 8265105231896812109908) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 7969669061156398088212) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1080969471201902603) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 864785694911365164) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653084887) (lf 1103478674856214536) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244301) (lf 8781623039076013375510) (lf 3244301) (lf 3244301))) (node (node (lf 10330573011789929414664) (lf 1116987273641295896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592305) (lf 112158642372660) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1103475378200330276) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 936839988938145830) (lf 3342661) (lf 3342661))) (node (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564237449) (lf 864793391492759610) (lf 14564237449) (lf 14564237449)) (node (lf 1621361843598311524) (lf 134703731245130) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391859) (lf 8191327255104513048646) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155655) (lf 94567060045848) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 112162400469046) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 1116994970625966138) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929839) (lf 8191029983444245594120) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221195) (lf 94567060717612) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1080980467258097748) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 936830093333495828) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1117010363385823243) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8855473077860397006892) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 1103496267310956556) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 936857579513495584) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 954868679756480536) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1035953265466703924) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1103500667102363686) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 1071957878195994672) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 131950455947288) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 12483117114) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027648652) (lf 8486529200181396406336) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1080995317645164718) (lf 8191246156226359771144) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11610988677) (lf 136348770959412) (lf 11610988677) (lf 11610988677)) (node (lf 1080969475564880044) (lf 94565113954348) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972254741) (lf 1035951068054077536) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 7969741119849947774998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 8456585227) (lf 1237015) (lf 1237015)) (node (lf 483381) (lf 1080963973643681844) (lf 483381) (lf 483381)) (node (lf 16711885015) (lf 1103472078725873686) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 972878685588357156) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 116555346771992) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 7822284278442500816950) (lf 15369609413) (lf 15369609413)) (node (lf 1099008066820260004) (lf 134702926594110) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375457) (lf 972886383511928902) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 14228185172) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 125358016593996) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8265105227498765598796) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919390896) (lf 972878683977744396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433739) (lf 102263641948218) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 837764095804915756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 9150666050922397696102) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 7674737329858134196246) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551422750854) (lf 868376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691405487) (lf 1026926274868150324) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 134701985955872) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 909828290939273254) (lf 3359031) (lf 3359031))) (node (node (lf 3422904355) (lf 126452293746712) (lf 3422904355) (lf 3422904355)) (node (lf 15503843527) (lf 1026920779055136822) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 1103500669115629636) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 7969885257028256448574) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 1032199) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 9150548947436481200212) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 972858889278324756) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 105561572507659) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 9150503889449974857772) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 1103490769484300296) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 7674611231267590848538) (lf 3162383) (lf 3162383))) (node (node (lf 1270046982769172490) (lf 105557411659800) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 106115624272048) (lf 116555346772020) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332287299617) (lf 1103489671851704356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 891813892698193962) (lf 3260743) (lf 3260743))) (node (node (lf 10773348923200854310916) (lf 11543756844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118760544960648) (lf 8265096210403906191418) (lf 118760544960648) (lf 118760544960648)) (node (lf 61030076604459) (lf 1103512764549021776) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 7969930299621600002122) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 100064618266648) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323595) (lf 7896161332227578953792) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574767) (lf 999873890375434248) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 102263909990452) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 1032298) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 9150593984532266614870) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 101165136347158) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 1117015860944044039) (lf 10403111059) (lf 10403111059)) (node (lf 4228341803) (lf 1116987273641803820) (lf 4228341803) (lf 4228341803)) (node (lf 66526426882073) (lf 1103512759985618956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178785) (lf 999917870841004064) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 105560230330392) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 126450951569460) (lf 55531042021443) (lf 55531042021443)) (node (lf 1035953273856082082) (lf 134702523826218) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 7969903263730184568880) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 8455913483) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 112163071557696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 1035933474525855808) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913457) (lf 8781623031379431981064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385041) (lf 864791193073483830) (lf 385041) (lf 385041)) (node (lf 1080969475564863632) (lf 6863008545114027376684) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531270608053633044) (lf 1117015861346893920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 7969759134248457289750) (lf 2007277) (lf 2007277))) (node (node (lf 47832447000599) (lf 136348771008632) (lf 47832447000599) (lf 47832447000599)) (node (lf 434221) (lf 918836583665713204) (lf 434221) (lf 434221)) (node (lf 16711950553) (lf 1103489670912180246) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 7674737337554715590692) (lf 3244331) (lf 3244331))) (node (node (lf 10625612834976808763408) (lf 1026938369496236056) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15369543813) (lf 9150449851752004452406) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 134704134553680) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 936859785516154954) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 14362001419) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 136353133035596) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 8855464088253328293964) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7674737324360576057356) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 1116994970222805003) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 7822284272944942678060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 136347898544234) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7674755344256643710998) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 94561490010136) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309487) (lf 1116998268757737524) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 134703462531104) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244351) (lf 101166210678822) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 11543150636) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 9150666024534118629430) (lf 14027382981) (lf 14027382981)) (node (lf 1071983720075411622) (lf 1103492972668338246) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309935) (lf 7674755369545411149892) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 837764098019508268) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1008922871877861460) (lf 15101206733) (lf 15101206733)) (node (lf 1108019663920054450) (lf 7969732111551181389844) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 9150539918246993887276) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 1103503963624030216) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 7674737332057157451802) (lf 3293455) (lf 3293455))) (node (node (lf 1302683) (lf 123151745187864) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 1008923970718318644) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 1103500666968145956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 7305793452179133595690) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 13690830900) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175202411205714526218) (lf 954865384040333370) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1630361895557480490) (lf 134705073422430) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473785) (lf 972891875701358672) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 112159246352408) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 12214845494) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 8855392024062220468288) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 828753600028393480) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887652990688889487364) (lf 123154362794036) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751783085) (lf 837764092583641132) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1035945570495938646) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 999881586956828694) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 125351439925259) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 1116987274044571692) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 1103478675661520916) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326241) (lf 7674593222366639472676) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 954875276826345496) (lf 4228112407) (lf 4228112407)) (node (lf 11953940561512599404548) (lf 136347495776308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603338648727339076) (lf 1103486374122078256) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227993) (lf 936853188446388286) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1089541) (lf 425995) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (node (lf 7449731147) (lf 1080969472141819968) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662138928) (lf 8781343810401557757964) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647215) (lf 1116992771199516683) (lf 647215) (lf 647215)) (node (lf 92484965266054652776169490) (lf 8855256905078282829868) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311307415701) (lf 1080989262411546724) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640382) (lf 891813891356016662) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279848181766) (lf 12482723864) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 1026922976333217844) (lf 69823350956091) (lf 69823350956091)) (node (lf 14966939803) (lf 1103472078994309146) (lf 14966939803) (lf 14966939803)) (node (lf 3211569) (lf 936838889426518052) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 117656200593432) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 918834387998048310) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 1103489673596534846) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457381) (lf 999913478834339920) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 125358553464916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 1080976068272013388) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 7969930265536739541004) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 1026926274868150283) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 8486367059599694495788) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 1103464381204840456) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293449) (lf 936831192845123606) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 954857684640038936) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299262110) (lf 1008918473160097844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025162911) (lf 134705073340448) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 14027382921) (lf 8265006138411358617658) (lf 14027382921) (lf 14027382921)) (node (lf 62129454243941) (lf 134703462809670) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441009) (lf 8191264204709729747014) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9739988966106397196292) (lf 1008900880973791243) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 9150611997831264501844) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 972878684514615316) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1117009264881107028) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 9150548925446248644652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 134699569905676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326229) (lf 101166210138144) (lf 3326229) (lf 3326229))) (node (node (lf 102815008776339) (lf 136347495333912) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 1117010363385823284) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062288) (lf 1103475378334548006) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391821) (lf 8781541985277836836906) (lf 3391821) (lf 3391821))) (node (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980291) (lf 8412724206189379584058) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 828743704423596040) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 1071978764487688286) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 1032244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1026922978078392378) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 828744803935240200) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 79174032212100) (lf 1116987274648551468) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 1117009263874359380) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 8191246162823429537812) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 117654858416139) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 9150611975841031946284) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 1103489670241091596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 122058139484192) (lf 3293463) (lf 3293463))) (node (node (lf 1261708) (lf 963872580610506776) (lf 1261708) (lf 1261708)) (node (lf 14161600707) (lf 1080987063388209204) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1103490771497566246) (lf 7181492323) (lf 7181492323)) (node (lf 3260753) (lf 936849889374634032) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138823) (lf 9060565016) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697860) (lf 963875880487796800) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131957436235950) (lf 101164197412872) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11611021453) (lf 131948911951883) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833297) (lf 1008900880973856812) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 1026943867457142880) (lf 1728659) (lf 1728659)) (node (lf 206716307046488) (lf 7969732112650693017622) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14295408787) (lf 136348502524010) (lf 14295408787) (lf 14295408787)) (node (lf 104466155389082) (lf 1008906378532012084) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762043093) (lf 1103500665894404116) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 882806693040783396) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1008922871206674456) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 7084387493895012302902) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 1103500667773452336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277151) (lf 972885284000301124) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 12885934144) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 8855392030659290234956) (lf 14027448519) (lf 14027448519)) (node (lf 132507057660081) (lf 7969759128750899150860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433745) (lf 1026922978682372154) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 7896044227642150830124) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070629994644) (lf 1080990361923174502) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 15033171992) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96111964126363120197550110) (lf 954868679756480564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 134701180551200) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 123153758814232) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 8486511180285328752694) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 1103512763341062206) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309929) (lf 122058139566174) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 14228111444) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 8412679184486756958292) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007219) (lf 8191029990041315360788) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1116998269764829248) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 134702523547656) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260685) (lf 828753601236353050) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 94566456066072) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 963886874261880884) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 1103478676735262756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 8191327237512327004198) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 11543593004) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335753) (lf 7822338323837052616762) (lf 14564335753) (lf 14564335753)) (node (lf 1621361844068098150) (lf 1103512764146368586) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3424627) (lf 8781623065464292442182) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 918839884214009920) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574823) (lf 675614717875765256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 352267) (lf 94566456066059) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1117009264277127252) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 8191327227616722354196) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 117656804900950) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 9150620983040286703660) (lf 16644571321) (lf 16644571321)) (node (lf 48934106603545) (lf 1103500665357533196) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 972888576092618784) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 963875879145439256) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1080989262411497524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 134701315325990) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 7453376415266868084784) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 131948911722507) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 131953878499386) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1026926275271098432) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 7969930263337716285448) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 13758472325) (lf 9060728884) (lf 13758472325) (lf 13758472325)) (node (lf 1080961229026328720) (lf 1080958476085526572) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522516036) (lf 1117015860944126048) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 8191102048734865047574) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30238247673875) (lf 1117024657037197323) (lf 30238247673875) (lf 30238247673875)) (node (lf 483373) (lf 1116992771199516724) (lf 483373) (lf 483373)) (node (lf 15101272277) (lf 1103473178237517846) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 7674701308757696561188) (lf 3326247) (lf 3326247))) (node (node (lf 53328528793625) (lf 1117009263874179096) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758931077) (lf 7896071254737473241142) (lf 13758931077) (lf 13758931077)) (node (lf 1099004218327990436) (lf 134703329247300) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 999907981276201030) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 14228217940) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 126457528238156) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 9150548943038434689100) (lf 14966972619) (lf 14966972619)) (node (lf 132507124760752) (lf 101164465848332) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695883) (lf 102261695397899) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 8855274919476792344620) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1080990362862747750) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 16107044888) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405471) (lf 1035933474257109044) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913288357932668993614) (lf 16443179040) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3408183) (lf 936849888703545382) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 8456585240) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 1035927978309894198) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 1103503967650562116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 7969903271426765963326) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 1106046) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 963886876946251860) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 999880487445200916) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1117004865827602443) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 918828890439909420) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1103492968507588616) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 972878684917268506) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845061103626) (lf 112155286732824) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953567416) (lf 1080980466318344244) (lf 12953567416) (lf 12953567416)) (node (lf 1585320401457315920) (lf 1103490771363348516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 936849888971980842) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 12214255668) (lf 125905692565667) (lf 125905692565667)) (node (lf 118761216065672) (lf 954865382698156090) (lf 118761216065672) (lf 118761216065672)) (node (lf 1630363545429098570) (lf 1103503968992739416) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 8191291228506517274698) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 102263641554968) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 8265096213702441074752) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 74773770272776) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 105562176487476) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 136355548954736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430150867) (lf 1026938369899003990) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 891795194289324054) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 94566456573996) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 1103464382010146836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 118754235842592) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 1080969471201902616) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1080990361923141684) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1103490771766001706) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7969930285327948841008) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 11543085063) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8855473088855513284672) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 7305586270103599759372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647185) (lf 963870384875814966) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1035953265735155812) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1999084) (lf 7305703369191469744150) (lf 1999084) (lf 1999084))) (node (node (lf 84022336846697872777953286) (lf 11543085080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 954865381221548084) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570708) (lf 1103496267982045206) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260715) (lf 7969885242734605287460) (lf 3260715) (lf 3260715))) (node (node (lf 10625756950164884619280) (lf 117654858416152) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 864791192469504054) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 134704671424600) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 972888582535184458) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 15033171975) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 13691240524) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1035940071595622476) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7969885229540465754124) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 102263642112058) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 7896071249239915102252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 1117024657439916144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 7969903249436533407766) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 837764092583575576) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309471) (lf 105561572507700) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321431) (lf 134703730999328) (lf 15101321431) (lf 15101321431)) (node (lf 3277119) (lf 1071957877524906022) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 1116992771602710582) (lf 14564253893) (lf 14564253893)) (node (lf 1108012517094375590) (lf 1103496271203270726) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342703) (lf 936856481612562500) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 954857684640038923) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 8855446078252865290324) (lf 16174948557) (lf 16174948557)) (node (lf 2040053) (lf 828753600833699860) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1008922871206674443) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 8412679162496524402732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 134699302060040) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 7969930273233320935450) (lf 3326223) (lf 3326223))) (node (node (lf 12550627475) (lf 125351036878872) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 1026938369496236084) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062288) (lf 1103503965503078436) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244363) (lf 7453376411968333201450) (lf 3244363) (lf 3244363))) (node (node (lf 1026915284114751620) (lf 14227767348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 8265105217603160948794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 134706147213416) (lf 16175177957) (lf 16175177957)) (node (lf 3506553) (lf 8781623070961850581072) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 116557292929048) (lf 1138821) (lf 1138821)) (node (lf 32438747488291) (lf 105565599039546) (lf 32438747488291) (lf 32438747488291)) (node (lf 130306155323589) (lf 9150539929242110165056) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 855785093397463048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797105876965343236) (lf 123154631229492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849709) (lf 864785690750517292) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 1117010363385987158) (lf 1761491) (lf 1761491)) (node (lf 2039929) (lf 82470351667222) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1080989262411497479) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 864791188308672564) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691792317210438565912) (lf 134702523645972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195173) (lf 828755800930730020) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 963882476215304216) (lf 6375596055) (lf 6375596055)) (node (lf 11953940565910645915652) (lf 8456585268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603338648727339044) (lf 1103489672657010736) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277145) (lf 972881985465417790) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 126456722931776) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1116998269160849472) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792259289136) (lf 7969732107153134878732) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 81605370723245044590002182) (lf 100064618856502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 9150404810258172526636) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 1117018059967381604) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1720444884563509310) (lf 972878684648833046) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615985488019) (lf 12885426200) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 1035930175722176564) (lf 69823350956087) (lf 69823350956087)) (node (lf 14899888330) (lf 1103475377529241626) (lf 14899888330) (lf 14899888330)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 1026943867054456856) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 954863185017077814) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 1103490773108179006) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 1071971072872398928) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 126458065109076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 1117004865827848268) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 675621310113693716) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 1026926277485690944) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 864785693569187884) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 134699301470216) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 8781587010278994346006) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 963864884028997656) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144030826654) (lf 112157300195380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038159) (lf 16442523680) (lf 14967038159) (lf 14967038159)) (node (lf 3178821) (lf 8191246172719034187814) (lf 3178821) (lf 3178821))) (node (node (lf 15235113123) (lf 117659287601196) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 8412580091001303466042) (lf 14564253833) (lf 14564253833)) (node (lf 66527500755045) (lf 1103512763877933126) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457393) (lf 8781560015069509140550) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188959098322862084) (lf 1008900883859898412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819243183) (lf 15033417824) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 1035944469642133588) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 101165002719252) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 116557293273172) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 8412724198492798189612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1103472078054785036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 936839987327189024) (lf 3162391) (lf 3162391))) (node (node (lf 12550660251) (lf 8456142872) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 117656200593460) (lf 13624713411) (lf 13624713411)) (node (lf 15101264080) (lf 1103478676869480486) (lf 15101264080) (lf 15101264080)) (node (lf 3490125) (lf 7969903260431649685546) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 9150593969139103825978) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 7969660047360073564168) (lf 15906676909) (lf 15906676909)) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1035930175990972474) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 7305586267904576503816) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 1116987273641295883) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 15301853284) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 116556689129556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800663) (lf 7969903248337021779988) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 1080981565829988363) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1026915281496997932) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 12348882976) (lf 3424537) (lf 3424537))) (node (node (lf 10335977612) (lf 1008908577555300376) (lf 10335977612) (lf 10335977612)) (node (lf 15235342531) (lf 1117015860944044084) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 1103492970520854566) (lf 7181459523) (lf 7181459523)) (node (lf 3342673) (lf 972878686393663536) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204359) (lf 7113736203) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 8855401031261475225664) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080995317645164718) (lf 1071957875511640072) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13758505101) (lf 136348502523956) (lf 13758505101) (lf 13758505101)) (node (lf 132504104607889) (lf 1026915279751774252) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8855464099248444571744) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 828753600967917590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14295408773) (lf 136347495776267) (lf 14295408773) (lf 14295408773)) (node (lf 102816283967642) (lf 1026920777309929524) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 134700107366420) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 891813892295540772) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1026937269984591896) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 8412553067204515938358) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1103503966308384816) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 13690830855) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 9150539935839179931724) (lf 14966989007) (lf 14966989007)) (node (lf 132507124990160) (lf 7969786150348663422988) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1695889) (lf 1026922976333217803) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 8264979109117012951084) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 1117019159479009382) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7969876227838769135638) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 15301640216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251522628260181950494) (lf 963875879145439284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 134701314785312) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 125351439925272) (lf 3422871587) (lf 3422871587)) (node (lf 15503777987) (lf 1008906380545622070) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 1103490773510832196) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 130854232637544) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078755344) (lf 963886875604074580) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023651) (lf 675621314945531924) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1116998268757737483) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 7896125292435443646508) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1103486371437723656) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293453) (lf 7674593216869081333786) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845061103626) (lf 100059182432280) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 1008922871206674484) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 134702523777060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7305703380186586021930) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275589) (lf 131952938975276) (lf 55528894275589) (lf 55528894275589)) (node (lf 118761216065732) (lf 8412634134196832010298) (lf 118761216065732) (lf 118761216065732)) (node (lf 1621361844068098148) (lf 1103500669920936016) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506547) (lf 999907975907491910) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 9060122648) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 117659958689846) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920055308) (lf 8855355995265201438784) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856897071) (lf 101164196823048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 100059182432263) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 15436071014) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 8412724221582542372950) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 972858890352525332) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1026943867054456843) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1035922480751755308) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 1103503963892465676) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 972891874627551264) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1008911876090232856) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1117018059967332404) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 7969885249331675054128) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 136348502523928) (lf 1335435) (lf 1335435)) (node (lf 837765199746654346) (lf 136351925076026) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 8855464081656258527296) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 8191327221019652587528) (lf 1974385) (lf 1974385))) (node (node (lf 13758734477) (lf 8456142859) (lf 13758734477) (lf 13758734477)) (node (lf 8855301943827497320592) (lf 1116987273641361452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522515988) (lf 123153758896224) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 7305676347593705472022) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830433718291) (lf 136348502573176) (lf 47830433718291) (lf 47830433718291)) (node (lf 532533) (lf 100064014286900) (lf 532533) (lf 532533)) (node (lf 136904298930389) (lf 1103478675795738646) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 7674728330355460833316) (lf 3162411) (lf 3162411))) (node (node (lf 53328528744465) (lf 116556688949272) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369674949) (lf 8412580088802280210486) (lf 15369674949) (lf 15369674949)) (node (lf 9003074083391570215076) (lf 134703463465030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440993) (lf 108864000032838) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 14362001415) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 13691076684) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 9150593979034708475980) (lf 16040714443) (lf 16040714443)) (node (lf 132506990543024) (lf 7305793435686459179020) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1302663) (lf 1080966174210916410) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 837764097147093036) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1117019159881777254) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 16643981336) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372719) (lf 105560230330420) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393488019486) (lf 134702925594656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424567) (lf 972878685722574886) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 1117024657037197336) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1116992771199942710) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 134703328591940) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506539) (lf 7969930293024530235454) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122439) (lf 1032203) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 8412724220483030745172) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 81370840039444) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 963886877550231636) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 7896161321232462676012) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1103496267042521096) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 7674728324857902694426) (lf 3244303) (lf 3244303))) (node (node (lf 10671579283) (lf 116553870114840) (lf 10671579283) (lf 10671579283)) (node (lf 12953567408) (lf 1117009263874179124) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 1103492970386636836) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 972878685991010346) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 12482723892) (lf 125905692565637) (lf 125905692565637)) (node (lf 118761216049288) (lf 8855392020763685584954) (lf 118761216049288) (lf 118761216049288)) (node (lf 1630363545429098538) (lf 134704670769240) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424633) (lf 8191327257303536304202) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 105557411430407) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 8412670166292385923136) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076833839) (lf 828752500516749320) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 117656804573236) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 16107159664) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1745107) (lf 8855464093750886432854) (lf 1745107) (lf 1745107)) (node (lf 16577781975) (lf 936831191234117654) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 1117015860944044043) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 9150666019036560490540) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 134700106776596) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 122052770775072) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 1116998268757737496) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 126452293746740) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139264549) (lf 134701583761450) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490135) (lf 882809992917844030) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 117660629778496) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1116998268758081600) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 7674521151578461880332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385055) (lf 1035927978913873974) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 8855473108646722584676) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 7674638250666331865110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 426008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 963872580610506804) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967005387) (lf 1103500666028621846) (lf 14967005387) (lf 14967005387)) (node (lf 3309867) (lf 7969903257133114802212) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225552) (lf 1080981565829988376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 918834386655871030) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 134705074077790) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 111063023288394) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 117661971955796) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 8855473095452583051340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 8781541968785162420236) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 102263037575179) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 8265006130714777223212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151126) (lf 1103458883646619656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 8191264178321450680342) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 864785690750451736) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327662) (lf 954875276826345524) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321423) (lf 134704133701664) (lf 15101321423) (lf 15101321423)) (node (lf 3309887) (lf 7969849215037097885734) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 13356277897) (lf 7527136375461634375738) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720617126) (lf 1103500669249847366) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375473) (lf 7674755370644922777670) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 963864884028997643) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 15033253984) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 9150593983432754987092) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 7674593213570546450452) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 116555346771979) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 963864885371519020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 1103512759717183496) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 101166075904032) (lf 3195157) (lf 3195157))) (node (node (lf 1269907) (lf 126450682724376) (lf 1269907) (lf 1269907)) (node (lf 5033730115) (lf 117654858416180) (lf 5033730115) (lf 5033730115)) (node (lf 15101313240) (lf 134701181108260) (lf 15101313240) (lf 15101313240)) (node (lf 3293515) (lf 7674737340853250474026) (lf 3293515) (lf 3293515))) (node (node (lf 125355399856260) (lf 14362001460) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094792527882) (lf 8412679170193105797178) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177933) (lf 5534689829625983565832) (lf 16175177933) (lf 16175177933)) (node (lf 3187075) (lf 999913473465630800) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 117656804573208) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 112162668904506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 954868682575216704) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058063) (lf 891813890416492552) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017446539126980612) (lf 125351036878859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607919) (lf 918828887084269612) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134467) (lf 117656200757334) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 828752501456273430) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801155093) (lf 1080989262411497483) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 918834384642424884) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900403601495457816) (lf 1103486372243030036) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227941) (lf 7674611236765148987428) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 1008918473160097816) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565911115702276) (lf 1117024657037197364) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1603336999258325028) (lf 1103490772168654896) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162463) (lf 999903583229689918) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (node (lf 3020251149) (lf 12885770304) (lf 3020251149) (lf 3020251149)) (node (lf 7449731143) (lf 7896161338824648720460) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 828753600296828940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187979) (lf 864793392096739386) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 819749698637578284) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070630109332) (lf 125352782151780) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162371) (lf 999900282413105174) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 13690830872) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 1080966172666970164) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899888282) (lf 134702523695130) (lf 14899888282) (lf 14899888282)) (node (lf 3260721) (lf 7305676356389798494246) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 1035951066443415576) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 8265105215404137693238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798918) (lf 1103500668712976446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 999917876880851032) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 15436177510) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 14227947604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 112158642618444) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 1035933476472012864) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 8855301941074556616748) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1103472077786349576) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 8191327228716233981974) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 1008900880973791256) (lf 48930482233353) (lf 48930482233353)) (node (lf 860289795624386718) (lf 1080976068271767604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038111) (lf 134706147213344) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 7674755353052736733222) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335813) (lf 864793390150582330) (lf 14564335813) (lf 14564335813)) (node (lf 66528037642343) (lf 1103496271471706186) (lf 66528037642343) (lf 66528037642343)) (node (lf 3482023) (lf 7969930297422576746566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496369373188) (lf 1026915279751708683) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 8855473099850629562452) (lf 16175079633) (lf 16175079633)) (node (lf 8121147495) (lf 7969876226739257507860) (lf 8121147495) (lf 8121147495))) (node (node (lf 936845489248239752) (lf 116556688949259) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653868811560468630) (lf 1008900881645305900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1103473177566429196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 104465953177632) (lf 3211543) (lf 3211543))) (node (node (lf 10403094669) (lf 864791188308672536) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1026943867054456884) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 134702523793446) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 7969930282029413957674) (lf 3178833) (lf 3178833))) (node (node (lf 10846928735012479320070) (lf 868404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 1026922976736215098) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 8191020976244990836744) (lf 15906480301) (lf 15906480301)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p31554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3ab472784e601ac0cb911d20fa1c9c3f487528e171fdc38551718112038c1208047013545be081814d026945b601a83b8a2d700dc1dc5169839a07da8b3c1cd03e944562299114a02f025480b46f1850a18b205ec6f10179425e028806f212d4596293857ca2c70154817516180a240ba8afc0fd088e036a042c0f900520084042515d8e46027a8adc47f0af9456631a8462a2af0d940d9515588fe193a8a9c9d913ae0cec4f551518eca1b4a8a7c26d20f91dce3fc8772a29b025413c80da8dd7019c05e86eb0fee1b4c03e800720fd452e15280daa16302f48588136a29303d48a1514795162a4430a8a96a28b2a245458607151d450e039827b01b544561449114a28311e43274081810244fe86381b88e0b0b3c382513d88ee036a89dc0c7056144e601e809ea26f1b5c3995135885e019c1bc83bea267019c1df407b80ce002403d46f58dea02f2898c06702a604da897c5eb07ed40762b4901ca25b1b5c3c150ed82a643b2895c6eb017944a605e86eb0fee1b4c03e507fa0fe08023f1c7fb0fc61972893c33b140d44960a9912381ce44860338080a23f019c0208078a23b0c5c1a2511b8dae1cf288cc15301ce099c382511780ce01ea88ac5cd0c5942ee033804300f5424e1b282988e5715a4232470580ce1c143d3872b03fe004c00390928e0b019c36d870521751d563e88754a13702f484d81b8a2271c0438750a1803202f485086c28e6f1e9c39b511180e206a427281448ec31fa43b0510f839e0972886c10b21011dbe3ac876ea2170bfc18447238e4602f2884c05b049a441e0e781f08ddb1bb405e50a3862e02f48518166a03b02f4232901d0dd5441613f8646a207431c0d9510185be0dba854c1cd215143fe1958c00a19f017c86750fd8d3a0c2287dc10b00e2069c0a150f980ce037c04d807b21ef1b5c37150f5820e04d210fc317043d43ce18682f88fbb01cc3ee50f184fa0d6a877c08d043d2f7e195832f17bd30e61948c38a1db019c073818f036604d43808716a05b01bc029902ca1d70a8c0f850e98f0e1d6437450e78e6e1e9c37350e581ea094415446c78d8e1e1a871c27b041d438606180cf21691b3e36787908fbb09ec3ee50df8a560c2286ec67d0d41436e2b790390d451fbe3f887ee8de71bcc05e47978f2e1ecc403478b8ff61e2a86cca2b21af0cac4ff50d58d0e151c35e50d383460d7a3fec7ff0ffa419a37bc6f70ff21b52868c44901b5433e0e681f0a10301c40d39080a19b088405e90a10e611cbe3fb872ea1970cac55850c98fd21c9a863c7170daf1fa436b46e18ff21b82844c65d21121ed285ec08d00d6071485e8221218b1c94861c7f90e6142b603590bc8e471bac3fb86de8d932c3c3038b0a8d8f02f436486f48d831c8c39586c10d8e1b4c3b690ac8ddf1bbc05e50ada15a01f2860c0bd077e1bbc3b4c7e90ed142fe39587a70ed942f60e28200a17701e40028134a173026c14986e1216f1fe439d50b580a60212859c0970886036a857d0af01791c063f48700a1631c043f486eea15f1bc481481348e831b1c3a050ad80120efa37ec7f70df942ae03c9079817a41e436950a9850e01cc16f820e8e231f4438850a786c206ca847d08f0e4542963fb87228e1b1fe438647658fee1d92851c70d21431fe4376509f8e2606d284ec0ed036602f484dd0790e25426606182a8a12f03cc04250958216050a381c7030fa21ca2849c13500f2424637e908f8fee1b4a846c71521171fe437b50898ffe1f820fdc09503f5421e363872aa10b20043e4c7fb0f91420e07781b2a1030b840a1507f8e5602f436386f283f70a0c11741f383e600840fd507d838a07fa83dc293017a1ce483cc7f70dd541de03982870fbb073410746cd8d9a1f7283ac67d0d7641ce803869ea0e3008c01b81f0a01719f4805435988e6191a1abc35901aa0d5a837c679075212f2836c1d703b219ca354c6750a621aa2835c7910d461b3e36787f48da31b443fe5069814e10aa833c67d0d791d1e3fd87468da31b443f586a2a0cb1a5433a83010d59418e82c856ea0c319f4351505f83a600e282ec56f09161ebc3c684aea0b71a2435e474b8ffe1d2a82cc78b0ff61eb282bc32f154d415622c8646a0a704cc16950518d2619d429586a88fcb1f9432e478d8fe21e323a7c6750d511b2e365874f05a5413e3c487958ffe1e52826c323064a0b0c116504b86de4126153829f01b5411e0ee8285045941160538184a0871a3c288813309ad410633086b4a07f0a0c115503d850208b23ebc6b90c721ff43ff87d6a07715b481cc7ef0fe21eba81bc677097940d624584aca0670c8c1939031812a073c141822ca05f01bc816c0f9010940ae3b590298fa21c0a813c0cd01a600e20e9c1d103a619ca812c0750d521a4434983d0a047191c327827f2043115406d4e859d1a39942678e848d5f1a44357501f80de02123cfc7f70f3d1ac633a86b0a03b1fdc3bf450384fe18aa27ec5030cd213f280dc6830a361a8a80cc6630d69405e142822ea02b1a842ce90138fda1ede3fd87b6a02317fc35a500f8ce219a40d081a305f14036236848101b5402e35090098d76401e3f590058ffe1ff2801c6810a261a8a800c66d0cd217542e78289041d31a66348c750a163242634c50f0a2a31a27ffc6830d453ff624c849b0071085e0ea8281042d) (ReplayFast.packedGroup 6 0x27ea930c27d06bd496692c8370a4bf494c2a3878924bb401435c4acf96820ccc567525b866a0db292cd1a70af9495e284905ca4ab16042ce525389161424257524d89164932928c509249f151c86a856f0f62201a926c50921aa12bc3c6c78d1005492e34a86aaa493127429f52478c0e1aea922c49720dd490e141835ca483155c1ff523f8a5e48ea91ec0f7016148ee24b84bea4731e2c3db859b0cae12b291bc48b0f1612b291ac497098548ce33b86b4a46305e40c3522f8d361412916c69b05f11f163e285f0a4570ebc2625229892a12fa2f8c6070be11f163e28778a44f05e429f5037875e40da912c4970979488e141835aa4431fb4351521f824e130a90ec58d0b1600e290dc4970a79452e14e914aa43314b42ba521785460dba90ac2a30c95484e1429211839e08b2907c08f01124822906c08f011a4812905c7ef0f95482622e840aa40f1fbc3514485888e121406d52058b0617ca843c06b0eda1da484386ef001e0802901c08f08761dc2900c01f03e146760d9919d01350d1e18b8346a3ff017c0fb51fd8dc21d9a8fdc37923f30efc8fbd15100f947d6022806901c2026c3f286fd0dbd47ce33b81f6a3e3010c8f7c0e900f947b607184070092027a8f5c043077e47a68a89116a3cf09fc32184490c4d47962ae91e3893a14f28f0c5ff0851477e06380c50c51477604d919d0369476e0d08142a3b30d940c88078a3af066c1678134a3ab12742aa853ca3a703940248409013d3fb6020807c9faf3fb4219843d1fad3fb67f684311fb5474601a810f02220f448e7c5c30b9219ca8e6c6790d69472e0488186a3930f441f4438785ba0ba41c383850ce5428e046826f214543d684782008e070b3c87a870303fd471e24a84bca2df09548b751c5837a447c84781fea38711441e851c188661dc28dfc071034e036a8dec03d081246ee88b91b9a1ee02728dbc1a9028546d600f901ea36709fc15446458c8a1ad28d8c5f70d6946be1ad835d235b0af419351ab8bf2097a8d4c34d01b5469e13e81ab22bd46960d59020a347148c24a906ea34315ac230519f86ea0ef288ec1a700e244728cec6e10e29466e22a918a85e70bcc1768672a0430a2c81050c78df21b8a7f8d0c703693fbe7f884411fdd44be11e912ea333102404e5197806e07da8cac56b0369464e3818206a3231dc437a86d30ede01f400483bca31f19d435a509f8ee2427a8c6c59903d5462e145862aa31312ac0915113826e444c0b4518786f60f428c2c2570d6907e60e981f8a30701f48c0d08f229d45fe36b807ca2fb19d4183517b80aa407a8bcc44507a145be21080b0a2bb114c06d515988ea193a89cc28b06b944de01981f8a0830eac2fd90410b51429e01f818d222e1b6438c90a7060544ce0c6803f00f144c607b841f016144be02381bf0136439c1104381a26e01f21bfc38106fe19ca211c05b04ae108c058512b83321dc288cc053203d43e63d8856ca17f099c85ec0e3008e090483f50b985fa051285ac32b02410bf634d82f685eb0bd433582fca12742fc1df47358e6a1d541a2408180ce020283fc08921714096044915c8fff01ac83f47fb81e24562360c06d0d81087e046821e8ff303ac230472b88661caa3fbc26921251fc6047912e8fd3022487c47e78cea40923f2c18f22dd1f860c791308fbf063c88c47d5886244ca3e9c08922711f4613690bc80fb019c03e407f80ce01fa0ffc06b03fd027e044809e844302341104169811605a20b6c08b02d90f0603683c0877f01b41df409b8112026a1fac08f07e90ef603683bc878701b41e1416b811605aa101c06b0405081e0358206840301ac100420580d6081209bc069026d04e60348138827701a409d413580d204d21f9c08f07e50276044809c8143022405043f7811e0fda111c08d04451f3603890b48f731fc43f247078fe21c1a3d9c7f10f711dee3fd877a80331fa400c479b8fd21e6a38fc7e90e3d1be63f486f88ee31fdc89546bf8fee1afa3adc7f70ee11d263ad87488e131d6c38447b18f661ec23c8c7b30f211df63d9877c8f8f1f7c3e647c38fbe1f0a3ddc7df0f751b163ff86c48f8b1ffc3e347598eb21f523d4c7590f511e1e3ac87868ec71d643b147a78f4e1f4a3d2c7a70f891c863d3872085771f4415d479d8fa21e923afc7d10f391c663e887188d871fe436147438ff21d7a38ec7f90e3919763f3865c8d8b1f8432e42bb8e860aea00cc6c500311b0e36180188d7f1afc00c407981ce019c03c517780ce06340748159007e01e28a7c06b229d059e0c68166a1c701cc87151758d221aa2823c095208d40f604a903ca07f025481f46af8cea1aba058c091016116ae33b85aa841f01cc10743ff812e0ffa109c073042508460398210842b01cc10a4233812a08ca115c095045508b604a822c845f02541174231812a08c225fc679097d050e0388142829301c40a4414b80e2052a0a3c071028d051603881448b5319dc2d445b18cee16c22d6c6770b5916be33b85ae898b19e426244c18cf2130225ec6790979130e33c84c28d5719d435546ad8cea1ab28b9c6910e9d085e0398216a23b0a2c868510382be06d203cd10300f14256038909482cf022c0828166810315ac04050b784d203b41b282928e6342dc39850f5832e01ac16790f487a301d41e8507d8ac21d5e24e85428ea7)) (q (ReplayFast.packedGroup 6 0xcac46841c78392071c3624ffb8ed61da481486ef001a04da7e2c5890b551c1690186d28baf09cc38245d38bae199c2e94ebb9ed608e47c14e2b8cfa1ae2709c5ff015e10aa421c6b51017034c015880a907b1ec42b7481b813a431c091480b8bee0ffa258d3490a564d24298880b101220f440d814f02a64d242838e2b08b201d403783e9071e215c425848b20c612c241ec81b1012202c0a781532692141c715845900ea01bc480853107d223bc1c7856f20b212d2415c017000e47e2405c0cf1016202406980711086158474d481b819e034c0378e1310124d242988ffa90174d242838e2b08b201d4037802b003620f47e283011042203c40982b70a5614c41f4881f103a0e3c245868f095a1e24405881b0772117441585f50c9e3aec2d5857f0d89202e013801b0252203c199926510153f1641e86ab0d223e7c411933100e63f147a8535988020ee29abc5f50b514d56021911726a70e6c9a8c7430da942862c0859a9cd30a8c1b8413180e201bc734412d826204b4850534f8da61d941de5339a3fa027241ed349269a14ac298883c9c271584709483d90ae20f4428933910953f162dc8fc4a69b1a5418086aaa69717f435a53499c56116403a806f07d94d1e08f84b4a3d70dd48f548b3865e22ca14ad11b052938667528e1902a63be29a1c07500e212542804f9f81a6033c34985609c5738ac7cf80d3019e158403880750d2612742804e2b9f3e38ac0388edf2686382c789815310114d163a183989c574d0c404851110ad382e03a807100de38bc70584cf1c554d0e7cf807100ea13f44285341865e225a99fce2102aa3812734ce69267e37ec038806f029a381299fc0711cd201bc7074e699cd2054c0ac8e5e9cd339a40a78e92a67b009c00d8128a677054c7824dff80e201bc7058dff1c253fee06780d30ac2009c00d812900e201bc7fd8e0b1bff05346ff4ffb80e23fec0ac8e649087215c0d88842a66b18fc35a4f9f819e034c29585611f3e14c40378071004e006c99a8e0b1d3605640948e64a673413c41c5335819e034c29585611f3e14c47fd80cf01a6158403780270036384c0a681291bfd3fee013801b029e054c0948e6c9fcf3fec7f385b71fd13fee2dc85bd1ff5497692e87aaa66301d47d64f9f8a0e034c067882110624cc492588130d5619ac34985611f3e0cd499a4f9f9f3e0cfc40a933782f20c8a99ad0f920b54cce87c86bca66320c441086a70a0e3c0440c830110261a2499886b921f343e4403533180ea01cc30185d710464cbe30a8824a65b05e40c1532b90860cbc41c50eb86562052780c32f101d3aee00d802921d60c0a70fc07500e201bc75d8e1f02a63c02994c5890ba9413e2459327209e410a993c11f24a54c9680f93238042083a03dc6d90ed601ec1de46c18d820802990c66d0ce2077a98fc2bd06454c760d084e902894c6e13a8200a63312f4094531788c245fe8bf8782a62b10bc201877587e60e643b08774a627031c062862ca62309ac07186eea61f41b4107477787ea18743d38776a61b0e2c339420784da081a985c061077212ec1f647d1822e13c40a5475987f24792148c08f0bd607143ff82010fa21cb414887590c394c263399307889e0e2c1ff5305828a0bfa981c7ed0f6e166a980c49525ff1a6c339517987d645e41f7506f8a6241ba32cc65905954bf62c1859aa5f717b484286b8a5f319f434f52f7830a060c02c80b0a5eb16242d452f38efa1ef2978c69b09f54bbe30285850bd94bb62ff80af04b945b61d283b3007143d600f916c91273cf47a585eb1ea91f6e3d987da90e743d403e487190e2224c43952eb8f121e5426b52e9812e024c2a052e78d221aaa972c1331d7d21c61968870a5c711cc2be52e18cba4b7e3c884ac90e30cac43852dd8a5a12f2449c33311254b6e2909228a5b30cfc80552d78b06167296ac091005a007404992d38252061a968c09701264b22829c68f20a54b3e245850d095d4b3604892cb81260612964c4970a854b1e8f9825ea3f710dc8fd52c584be4b0e00e802f03ed1b2e36588028eaf025c04987568fa700f488b90f70fa54b0601680c902851ab634986ac8f731ee440152bf819602fc15652bd8502075410852bba176424409a52b984f64aba95bc05d01614ad60ed81dd0ce54ace33981dd064d4ac604682650de54abe0e68210a55b023c21c8770a55709cc0cf86ee870b13c41c283d0a5530164953c0f5049202c2952c6850d754a8e13c822ca543073c11547fd8ffa1faa94fc58320294a762f085a12537404c350528f80e24a3a94cc49d244d4a5e2c1859ea52b4a0c06d8093064d4a4e31d92918d9a1fca8f4d1e907794a3e03a84fc85af10c48fb83c285a30b4432a82d6a51b00f4202809ca517017c094416d832a041c0b6528984fa0aa2943d12d08c54a1687b809aa31301348c45283812a0a0c06d52818956147237bc4ab0dee445a18dc31b06ad1bde37b81228843108405885f9090d49fe35a8421247949f636186d4a16301a4858527b80c600e293cc58f24ef1a64339473184ca0a4c39890eea4eb09940df8237044149ce21f85b5077d40fe0d0811302950c7618e903ea4e309ec156526f8bde49b619a8219064149ae1ad831b235d49a612a82b381ea02c2155c2b3018a0aaa933c349057a0c82932c0af0311498e5008a030bc2) (ReplayFast.packedGroup 6 0x41563019054a82f1e4425a5415a2da16a2a09c6030c91504622183fea0bb17743504ca98a8e417264ccca90a12326281ac3952069503e1c1844b07fd50363388322a8170f9c02b83eca77b05e49de54098d221762a03c6970bb1501604b8ffd097a12fc1be8125007140e62b790390d3d481e33e9206a807068c1ad4bdb86562f6a5f1c32b17c550060b28184a7ff0adc16553fd8cda173a9fdc30d1acd4fe6344833d0d754fde01a802302514fd60b88184a7e71e443de53f183ba073c2d5537da6fa200a9f7c6970b9d4fb6336866709f54fae1d592f4a0eb18342ef9074a7d3196c25753e7889e18a29f2c7ed0d414f8e3f686a4a7c31f243ec8638a7bf1a1430686b898fb31f464153dd81fa0ac29edc6910b9d31f63068c7c98ff181c30a8c7ea7b3181c30a8b94a7af128433953d586460cd498f53d3894204fc91753d1a4721fb29e7c06303ed4f3601181f6a7970a8c327506ba0d612d29e4c32916754f1e1508260a78b4f14195832f17b14f1659a832916894f0e1948b40a783181464053bf8ffa1a8a839c6070bc241ca9ded0190a7d4eee3039074a76b1b4486a53a18be2181c402c7c7100a1aea9bec7ef21b94db630692a4a6d716e483953698cfa40529b0c7ed0d3d482e90585f0a64b07541408232a63b0f642e9531786120db24d1c50f134511de23b83ad08554c565ca861517414c461428628a60319f43418b2e96f714542848b7aa58f0c146da497b8a2a145c4bd52ab81d64c5a3bbc43b0eed477607091dca147065c851408181d6020283fc0e320fd24062ee8900a4e303b49b6525f8d664b1a2dfc6850b7d01ee075807aa4ab0ddc98a51db81124c428e8c06b2555440e0739102a37b1a1c92f42d781d60b5a1a3c26f068d1c0e1398702a333114c8e847fb886a1fea810c091204145be0239360a2b301ac9b5513984f64c92899c6792601108607b8420a00703948cc4ee9808a026a495c5f722b1246607291bc92230564899421f84de087a395c0ef0e551fde07687f68fe310ec3f841d783ae4e82487c42f26f9241e0229368920b044c98e48f981f249c247bc5db24a9221e19e905a910706ac89c487f8226476a43bc0f722dd1f9603487e4901b203442c80b090eb0ffc24b837d098521660108023107708b406c83fe8d8316f4360483782f21502416c1790a7e19c4193480d818a031c116803707fd1de63bc880d1075209e22a828501b520361998827106e023c044882d110617d443f920d0f961f3c3f7877d081a0e3c1ca8875092e12f440685230a6221dc8018886905b20dc04780890bfa17e448f920d0f961f3c3f7877d081a0e3c1ca88f9092e12f441685230a62241c801892c904f248c2fc88808ef320ec41b808b011e023442c88f71232209c3bc90050666243c4408179120a244422e8185049e02940558ee91dd6113421049058a8a15544958905030a1a1c12a86bd27670cd41b7520f88ba15b2413c859011e20dc044920f0816244422c88270af9246642c832f11c123de41d8859106e23dc488920f0ef240144878179253214fc3388323066a241486a892a921f0cac46648f7907615dc413c8590a5a23dc2998527124e209c482890ba75a1b3c801487b910217f448d4859906e023c044833310f617f448587cb0f9e1fbc3be920f081a102c1c7845910b2243c1ca8579123223d491285072766245c2f092f890b320dc199887b0bfa2164485c08f011a48342f8892090b320dc199887b0bfa023c04487cf0f8e1df4402920f081a102c22c88590c0e4ed448c485990b215149da86b91c561a1c48593b30af9242e2aa890aa76b4ed41ca88ff0a5a15f243dc08f0112023444686070be21f3c3e3877d100a483c205887b08b215f42bc85330a8a38ac443490f8af2243a9dcc17927014ede0e6820ea76b22342fe8920a76714cc48783950a6223d29d8c333110520de19988370bfe21229d7c2bd05ed4eb608f92cea757148c25e53a98a5a48929d3c4bd0cd21d3a9d2c27b04294e8e019801f03ed4e8616d8212a73f0734109539d8d320bec9cdc66f0ba94e6631e92910d494e5e07486c0a72b19c417d51d982b200fc8ec539386ea0f029c8c44f10570a1431346c190561b02103c1c5040d4e3e195832912d53ede7db8fc70bd63dc294bc395252d4e3634586810d0e333a9c5c6990b12173a9c4c0f905614e1e34d84f505f51fa601e87e8a04301bc0799020a70b15ac2325383837a09cc0ff41f5839e07d29c0c4970a7d4dfe2c88038a0e719f483986b8a6fb0ddc20183f2a6f70c9c1af503d83aa40f21cdc04f0b320e6a9bcc1132101189615485f90561188e31180d90c494dde13d8210a6eb1434288851318ed4c0e3b483bc920319fc2c093030d4123ce48088f30a1e23ba480c5150a162402410c82100ea01c42848515103e20bc27e854509614c6e2de931aa6e7198c32f8504a5631b4435c4737a1de1cdc958519d81c246729b8c4b1105d4dbe0ce84d3026d4db6120809a8baf066c2eb536b811a0714361536981c202729b3c4070139206e02280e110354d962d493638cda130a9b0c241013d4d7e3f986a4a6bb09d4812535b837a07fa2dfc60d0b7d4d26306833d25494cc634086a2a15b09b4856531f8ffa437239dc71d0e7547e62fc86b4a18f05540c781b8a0c7009c00d8679025141660bc931e8393))) (q (q (ReplayFast.packedGroup 6 0x150ca388ff8a9bf2ac49268aa28da3125c36854dd82f2150c91383f928e21582a6dc33315bd44f6234913ca2bb01d48ae54d988162b72a6ac17925912b7682b8ad995b22d2a555cadd1555415e1989056a973008401994aea963060ca45c18529030164094543185124c3a975c5a900c607c2585c48b25d5102e820840a913b031c2b0440b913a50c42058179296219dca408693093a15743398543058a2c2aa40c17928e2158406392f6a8ff2c6c9268afaa0134024351543f822e051a5aec7ad10022d72a1dc53522f1490e94892f8973b127c3394b998c0e51e25cad08b0ecd2d76343854717391b460bc86d096331e942f14b0b87fe008ca574ae9864e490c1914abb876616b23e7c1e1071e16c2368c671094a519401094ae8817102c50187cf113a05e48209233081650c42a28abb283a27d428a8ae916161b445b18b2f08ba1a0c81d46d18cfa1b44a414b0ba83a2d745e8948a95d305e4a588ba10cfa1b445cc9067288a38ac19a8ae917292aeea38818525ee024406280c7209a46bc406907c8f9f22742058b67287605e455d87cf10061fbc205941d1ffe2c9255dc40b287d1f3e44e923308162e145c1943129aa2e22205d041113a48cc0bc87cf283a50c42a28abb29020ccc5798b1315d62c6c58b8abd08ba2bb440088070ef61ec42b6850915f6061424e80990a860fc42054aed8c0e1a2435c4ae9864a0c8c301903d0ce219ac2ec940f0a852aee44e81790f9e50c42a2941d208248cc4ef833313b614545748abb16161a0c35187eb0fea40143d894830ada11745764b0b956a51fc55f4abb95d252c455d8b190d061a8c3f5900520b638aca2283350c062c2c1928323207a19ac2e84ae997a22c44574948b88ba40ea4efc33313bd1f3e3e7944095c70d748264ad1889a0ffa3e7c17920822274a18854529722b5ca4583350f9e14545719067065e0ccc4038ad115be1ec4907548b82f20c8c338948b0a8552e6a5885f526ae52e41d983a50ce20b0c162902707fe150aa18c17928621502a6bc545253153562a29482a9a7181c1479478a9a31fcc3e185c0a99f1624a6254bf8d2e52faa66d3ef0512083aa65c51712c51cce1e683ec803306fc00c873321dd53260e792a2a98f16242d654c5879a4fbaa61c5f51f8953062fa85b0a97f0f342ea4ae586662b9281dd03b0d4552f622e94bb8c0e18e2a5cd4b1206616aa93bc6770b1249daa56c7cf29595146a288b6ea96f29d42ef8a78a96b31e428d89aea9670b0c19054b18cde1634a3254af8252060aa56caa106622d12a38c0c928e13fe62268560804b024c01294949fe73fcc78a85691ff152aea468320a95300a40ef822901b5529e2a3904ea947024c0179464979b19f4341867f179952460a282f4913b0ebca51489b913a226ca4854a595460cc45a354a3892e4b449dc8179097a150ca38844d0a461582a4cc06f00ea03040699498a94327c4a4fc33113a5526ea4d89730a262dcaa4ecaad06622d42a4dc51b0a1e25c2a4cc48707d1525e13c80f5055952561918325012a5232a49c093012a0c92a48d48d0072523e0ba9464a91b0b0c1628038a397024c8e5548b864a20340c2548981b2031c156548784320c92a3fc60708ba51faa42c37d07fd520e3038e2aa9030ccc58052a58a624e9a937c5850c2a49bc952547fa1f238aa9d5c495275551f62fa918e896f19a425b874ea60b0d2415e9304a8f7122425e5479a5264372a3bc4950a4a12f2a3ac60d0bbe18e2a39d005288948ce2fa9232a8e303540d5904ca7d717ec9f5545d8432517256bc333065e2b5aa37c11d030532a62848ca8a86320b43be85fb28612f4633e868317a12b761978adca8db07944ef546b84f61922a34c6990b2219ca86dc1b121b5519e81e8320a893519433585d9289240f41438324a8cb0c9c19182830459518e1998adaa8c317dc8e6545f857a44caa2ec335064950d69dc9434a8b70e3c94d5459a0261a7aa2bc5f525e9515615e83530641514e24b806300be130aa10c61528424214952545186662bcaa27c1e514b548562fc92148c4b191c312864ca89b17b48428e2aa7fb4ff427d529ba5364bf25a7d421210a5112555cb4f15554b7e96f87bc8f4f07944ec476d8f4e1db25a6cb4d06622aa2a25c66b2893083c2ec5055823e12ba5cec6b920aa15b258acb9d06662c52a23c333162551061979440a87f50fc5a454458c2a1a1435c5221856e1f8c9105443872a48e2a20c33315c150fe1988aa4a87b50f4571c32f06662b8aa1ecab106622d52a1dc51912e550e632f86610b9d50d69de85f90bee50d289cc0f92271505ea0b87bc848b0e5412254378a8e1ae2a1ac77d105950ce15b868d0d894416882864ea86305e429f866d0ce240cc2d78419030950be34c82faa85b1a4c3a7542b893a4bc25a9c33316a54b4e589833317352b661998ad8969f0cc45a74aa786622a9a053c0a725a550a623c8578a84f1a5c1e684faa84b11d43234b81971218545c0459f881a4bcc2cf54238a661d3a82ec67f20b94c36301864a87130e249864c8f8a16145464754218b0a18542f6485981fa0aa241dc47f0c8d1f3e197833315a51df641d8859101a05e496942458f961f3c3d9877d252e0914206541f889e036aa0ec2bd06920c8a56ec33315b9506e0bc85d90cd214fa41dc033006a20eaa0cc4430ae9) (ReplayFast.packedGroup 6 0x53c4a2048299052306257ec3030d552bd60f289da95c70cbc5b84ab78c021ad2492c555253122ae34985290e9d226e299915a91171a54a11488582e251c243ec6870f2e1ae243ac5f7014e05e443a802928c921e63438689178121d60bc93bd06460c9c82285570ab24a0a414c32f16d520963b9878088f71a44a11446b8666279a206c53325c5102e84488f6847f05c419140ad88f611ac06d40a7814e02b42058afc815b20a443c840b081a209415e82c30cd619c411f80a7015a05e494c85430a8a157443a812720ce2c345834879a9e22092414cb9b104b2094455840c904b103458b840b014e08fc412817906460cd4583867d10520ccc9da8af490532da4a578b74904b323c3cec50f18c9103605394d8847f102c05380ad171d029e412879d104a029c16282c30ce208fc2068507097e12f40938829066621e443e9206905308fc0538671081a141c25f8127097a209416183a311351036206888b110910362068884847f24941998829047e20945b04925904a27e2414c829047e222e41280a7057a19c40bc92270a8615141f88333156e2c0c34192b2905308fc206c825014e0af459286831712160c161866f0cca19c40bc92270a8615141f8907325f62e14301840d1701209605382c5058619c4056888b252a2b8c28384bf097a049c492851b07462094414948c924b24a4492920695c7029c445929516520af433892270a8a02b45e894e10d462b8c55e8b1496532ca444580ad288d2ca6053888b11464a54161867102f2538491385430aba21d40938ba291172e7c44280a7058619ac33881792532150c2ae929510ea049c594888b20cf141c9a19404911705e42a183f125321514199931711162e8a594c671253215740bc854310ea049c1f885450eae160c16193bf289a2d3c83386031652406c4078ba296530af4448908516514efe4568ba2a6ff41241b853178cfa4ace83386a2a52b53c405350678fda1fac3e49005240a51748335207874600e2842c2c5058619bc3358127007240ce1e785ce910b2e7c11f80a7058619c405693b902f2150c2ae8875024e40cc1998885174540ce4538ba38a465012571d2cd057a0b141618671277205e42a1855f03062b8c09380d1018a00e41fd80b103092e7e0538b9b8ce2538243ac4c3030e106443a4b778d2e19cc4efc58f26fd029e5bb80a713bd22ae58b88aa96ef029c4fc4b6195e214644af4b538a322512596c38f28f52c6e3438133110e1e5e3cb84d6962717849be948293b30cbc19989d8961b19f457bc6a3157b1fac8029067066a4c5a3bec67d277d029e0538b170ef90916122859c954309a4078907a8efb22ac0538abd29c605e419183270efa2a841998b0c9543538419a848906662a8457b8aeba1aa481c4014aa182f250742c1922113a91df60bc8219015a1df42878b7b16c91df619a867d16ee1a8c3f687eb0f924014902906707e215142a040a78efa2a8434d80a70cf2125458940a795421df4a478179093a4a6419194650a86157c2ae8353004200a401b83ff014e4a52550c8ab29c62a8455e817906460cd41998aeb161b143c28a8aee95d719f419793b515a92a8645594e302f20c8c19a8aeb154251bca6f4aeb82f20c8c19a8331294a52bc5a2477d8efa2ba60bc8aeb25311df6455817929c20c9c574866328e215043be818508361ad255ecb0d157a2c5ea51817920665194193903d16592c3611f8679161a2af424a869b162705e49594b0d82f208fc574947127712bae2af8ae8957b08fc455c49729c1222629192288ef70ccc4f5440da362503ca24423fa9d602b4a3380ad28a22d4c11f88ab0ce21994335866f057a2af40568b130b06222458d817929c2489c2a1854528e215741f88b4f161a10348268325050a086481e90850bb22c5c8d8940e881b222444283350696416c06d8801208a1dec5758185072a026420648ab815a22240bc8323064e40cca328335207a22ac596c179064e077401b8323069a4a6424e855d0a8652a482283fe915751bca3f423f96a65144a2082bd0cca19c40568ba3066602b459680ad1736160c0bc94e1244e150c2a294710aba0fc4455823f16c122ae45388ab208a46c406d8b9f0696521c84254258bee5092a20c17929712e8e1998ba296a702b45a99440a9e305e416294b0a9df17dc21550858c0e2bb484285eea9db0cbc59354eb815a102c5c7cb0506662e3aa74d0e908c12d4e19880ad16a55106a208aaea6bf1d6c36f42458f764d7a11fc395048a17cc11d823e8e6f099439b54e78bba29d2a33cb0106662e1a910c683244151460569450a7e70b24809c69f20264b5a94bc5190a1626c25c1c68f056e197257fd3f3252d2bf657e833316fd1e7657f83331705167e05e879d0a9d08fe11f859ea75f0af4a3393aea91f00cca474ad795ae2d22a72c17929612c1e5838333172144de02f9136a9c727aca6ec3331409536e2849034a97352e4a324b7796ee2daca57d46f24995276197949ca8ef536c5a8525d8d0e181c92e856e900b2014368c5830bdd02b633a8179015a1b443499299093a15742a192b307fe0b14011837d030651dc09440ad82f219d4a5786930eae4a6424e85450a8612c41fd92b3291a02b40c252b3a5665192a57c17929ba19c4a328021094a125ca5746d18da253823bec1790efa1502a70c179244e)) (q (ReplayFast.packedGroup 6 0x33c2b0890911e623ec013801b105e04a429a811f1d19202e334802b003600a47cf853d231e202c20b90269017202c03a806f07d2104ca4c4abd9062151c40f48cf8cd2219c7cf906f0cd2034c01583ff0a7923161668308908724bc2a38908903b22d42a388bc80cb1a4c032881d114e1a4c33480d30056468c195884311a1207603286930d2e1a6c33480d30056207446291a30656210c46448c580ca1a4c34d881d0a46468c912838f075e240433480d300560cac462884387fe306240ec857115a2244407901b0a464a3c2a28abc80cb019442b8843119e4a3c2a2869b0d2619ec40e88310a2a2bda467c85710860194038806f004e006c28d88cb825237f2421c0650d26215c038806f11f64cf441785171bf9019634984e300ca161645392990391019641c84e30d2e161403284e30cbe19a494c853d06561f0e42188ce8b0b0cac94c88c880cb138c195833300ca4a6446a40658bbe19ec28386a30fd640143f986cd0f861fb43e484e300ca41d49ef819f0b0a4a644655291a5221a82a99c14f029a385293ed27d00f951d636881e10432096a977c5f90546192239bc6992a2619bc17f45c1851a0daa2c2c60d0cfe4bbc2c285ef28ea51e421c85c1038a03c439b4915875e4bd2479c4c711e623ec2848914aa6317349585271808a49c203dc43100f50d1e0cb8346aa5f0534a974fd78a8a3f5a8f0c0af23c140860d59020a2df038c8b74ee981c23ba2a87c5fd2a1d04b6034812ca15f01a48574ffb80d23fea849c5bd21264c6aa97c18f29e547a60a9807b20521f8400a800523d154b602a905eaa570a8414d80daaa531edc2d05527844a0c9297cce7b1c42053c75e47fd8ffa4be2a92d2670692091c1b753c7814a4f1aa91c05d00c20602a90c0d501ae18a2a8fc091012e10a29ebc093012e150a065d45d27ad009604980950192032c8d78024aa3b03cc05843a78b160e9c2d4551b8cde199c17c55198e1a1b52a8bc5cb0ce554560d5835aa3cb14f42a191e5034a036aa89c6990ba954461958a06a91f523c01c550f8b1a07b42d553f1a7e208caa86c6210465542e0c48185021a4a2a605cc0b1879127e2c68f2082eb00e40ba9494871b127c1c6538d865e2c825cec69b1739326e9c68c9aaa13146c62054f585d219ca7b4c32915353c8e0498095064d3c862fa85aa9c8f025ca7a4e4583560c8a71ece3d1ed2391c11e8f229c7b38f411b82411c8938f671e82391e41541ea2e92feaa0b111c2b0550386620cbc54d51a9817e032c154477786f217ac2de877682ef05dc8d4550184f208ba97fc49d25fd41f683e8540a9f30364a7c54ff866a402aa7ec1a10289426606a9098a9f751c494451b3a62646caa7cc0c70551400e0249002a5d719bc0e892eaa40300cc90054f786920c22a7ac37d00712b1e1998ac6a1970cb48654dfda9e239ac6fe81531cc553ce0818136a9e3384470481591d3138460a6814f1c213f5e21c8fd6a9d70c2473454e1850608caa6fc5eb0441536617d82f7034e05125f1cbe3065e4f0aa5cc287042152be145862ca95305bc0c14c0b98160cdc5ea50b9a1720bd2a52cf9d1f7e1adc7e154a3894a05dc813949d95a2150a813c53d0a7e0ffc0bb9026a92305cc29f548f824a05d40c14bb38d3251743394ba997522ecaa43c03f222d51fe1968a2ea24f286c51883371489287650e912714112f665a2832b17b151ee17d9477822e19caa38c0c501860d6a7ddc69b21093e6e7cd8fbaa7af1a6c9eb545d857e5172898c05d226151be16e8672a8cf13ac26f8672958f0cac563545d858200e2a28c62d0c99287619e833f14394ac61448210a01319f4804429184ea0a425edc67d256112b632984ac96932f6c5a44bb397c20cfc5d94f9b9f7a1adc7cd544d8d622bbe34a8302932f2bbc4cb44a18d3612841608672a8933ff401c8125097d319e6338329065e27baa23c32b1461319e63389f094870cbc5214b63865e2d8aa20c0af084d501633882f6a77f3e747c383651e054ed6030812897530cf419d8ba8a45f05049174be397c62d529bec10f022219ca43cc67d10f14c5e18682f6907f0cac41f52b386562322461c8c30a8e230294ac32f11d149b60868184a48301c4067835b05e9481e0528184a353129429f5085861a5242839c6a121ba1a0464dc67f193541161958a2e98cf0cac50e4c29865e290260ec32f181d304e9be8e2a96c30d2c8d44997932e3072577caef0a162bbc28c898c960f006c015806f00ea0ee41f54afb96c2491a4dac45107d926ae4d5850b0a3226d2577cc130a26262a4e7cc89139e14346504997985214344cb4875a362199443a495d95de142c28c895c95df2bbc289895a9357319c28989aa956f104c35a496395e62bec2868962910b2c1c44280a70ce2411425e83a922b619e455b50678a0246dc27d4bd187da502c80f4885960e2f444424ca38cfa1a046514885960e19e455b8885160d4116583852d014d17ce10c85f2983305e42a14bd18cf246c4053849702f2519401b8bd0910b029c0bc93b9064651941939045110a155c014928297a34ee492085428be70fc42f94bc1861a0bd25d1c30d05f52e7e2c185ec97370ccc4f24b8f88e615e25c4c1331d792e061e6852707d52dae13e835c96c349b43684b29a93a51da592c6990ba12c5e303929325f12c561c78900960f) (ReplayFast.packedGroup 6 0x2baa1e7c58f079e175235cc67f0c2a1ae2453c66d0a7e150c1c58ad08f731ee435e48a19142257c28a895a91472bcca658b009143146c28c8af0912f25744b147a18a9e05a438687a08fb718e43ed859a8b83402ca3c83350b8122567fe84bc8a97152c05e48918866067c5504735833e0d0442b43158b9a0faa0e5c31503961cd4877485781e210cc83d48438b061eec3e394750b3920c630394ff06de0a34a3c482fa7c217b2410c0631c8d207e3d688010ada18c435c481d80e252540898038903316f42db8fae902b099c9cb480f8f6e1e2c2d082c909651b2e34486cb20b5202e1918665064a025435a85ff20991f0e03391288def16ec331853e8b77190435a4585807e041407381692a32445a1cdc4030735138e0ce84cd29e5134621e919e896310c4267919e860f025414080da856b10dc1bc83bc8393101c8dd41c78ace064c8814135807e1bda069c4ab0731033e032885700ea01cc03881350a0e071c0e493310fd6401415a88ad0a8e43545ed83350c06033c44882ff0cde176445094451145033e15a885701a6033c2b08135038e0724456850726621fac80284e309610ad615a8065026a071c0e483070a0e215c99887eb200a1a74067807500e601c4013830d06124c14746854721aa2f6c19a860305fe19bc2ec92b2856b019409a81c703920c1c42b869d01a6033c2b08073004e0c3418493051d1a141c99887eb200a1a0403a807300e2151c86a8bdb066a180c17f82b51fce01d403980711eba3ab42dd84d10d89138e0e382cd21f90c1e283885726621fac802869d01a6033c2b083070962202c29a43078a0e0c1c42b80d3019e1584039802709c622f49828e8c89c74cc43f5900500ea01cc038854721aa2f6c7d68f51066a180c47d82f50ba622da183c0d3019e158418388b310ae4cc43f59005252a12c603985470b0a4352183c0d100e601c42719240839304d40e388970d3a034c06785610a6a125c18341c790a207240e380d3019e158442b84b1108601c46ff87c31cda054c73247c3829e056474d44b190ae12c42a3886c839304d442b8027003604a40e48531108507260e380d3019e158403284b1114e203c46288b90392033c0398027260a1f0a409c6870d964352407c071101e4b9445c480f914e01cc03882fb057a07223e1c32f11c9138e15e82fa838f215c4178abd096104d627180d3019e158442b807500e601c440788130cfa1f0c83087eb200a20642a390d51c163f8c7b28edf1d0a205413984d111f6040c0cd814f026a071c8c948199026203c3e190610fda1e2c27180d3019e158444b923b11de207c08f832b095e122483a47c38f86204e42b880f102620642a3851126e12066409885709c648ec47785171041204e40784e301a6033c2b0807100de204c6fe881e9027215c03a80710a8e12c47058edf1d0a053c417480f89c60194456890d10ae20c4288874f125e4cc43f6878b264e48ec47e44e381a6033c2b084e3115a4cf4405c32b2772235233dc1792819138e013801b09c604a22c2c8f31ea1138e42b80d3019e158433d84b109c6382c2c288a70a1e01c476f8813101d161670584b110ae01c440585851dbe20bc409c1531e25202e705850f092e01c476f92271e26054c87544e3892e138a33dc49701a6033c2b088570a8e138e44b8307865641d2032c85700ca0c1c33d869d09621a4c2718abd0a224d0233dc857060e19ec28d80651032215c183867b0a363c0233dc06509c60c1c335858512121a6c574832911a1161642b8511105d0c1e032830709c61614258832f114d1616032830709c6215c06880cf00ea01cc2a2867b0b0a1a54348869306ba2074481890d067a202c7e58f570b723f42405c69310ae009c00d85310d4e04a40988abc8b0b1614484467b8cf60c1c42b84c7108519ee032830709c61a5442b8547117a131c0388abd036204cc74986a71d31138e42b88e509621a4c474854711b10c1e032830709c6151433488950656489c45f4307865e138c42b869d00ca19ec456889110ae0344067833d06ba203c18381b11dfd19ee34d88cf112d138e34e8065019e01cc013867b0efa0cd47dd881310ae19ec032880b0efa1a74039802700360c1c70f8131025222d434b84e30362237c29188fb1e9d138e78284e31e0522d646c833d1169204e032880b019e1a74069807100de131c2b08813060e3afc99d8e229027131c33d80cf00ca1a7403980270efa0cd4842480b8cf6019440c877d067a202c40948b1887e06f4849467b80ca215c33d88e921b620c2411c32b0689202e34c8823265e2f6a3e1d02710ad019642b880b00ca409c0698065019e158441c86690f862bda40ac07300e23d941678ede8f87202c3e188c30efa2324405869d00ca034c0678561118601c4458833f1182205418492e491634a3c45848c981a6019406785611f3d1f0e0698065019e1584334880b0cf61a6435187eb200a489c0698065019e1584334853d1186197c94788c927be1f0a947c32b107141d691388c0a0df47e405350278a1e146c40f48c390720194837890d204e230a837c8570a8e20e474690278a8a3e7e33492269d1b0cac46a4af78656489c46a48c38656230a26ac48b09a923ee2de936a91e701c41678ebe9017019442b880b114e225c25888cf8a8e22b2405c065119e202c42b884301a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b043218a7f19fe00a400d91f299ff190c3608a7f048e0a8c14e90e524be019c332823508ea11bc1ff87030316501467f8dcf1bea34446f18d8d0086101c21d935c99ff19d467f8dd11a2637946ff8407145217745294cff9452019c6c785b707b2362c67f8d7b1b0e057c47d82710e0928a64fe832b145129fe33b86791aee35e46b08d6b0b6e29fc52e8475072a2932360c6430cee198432f829d08ea0f4c2e78d2304224f3c6bc8d6d1ac209d613a86c09a4719dc33c802122d51c0e33b82a50bf2452c8a68091258900b633a82a3061a348c016810b1a62043469f94cb0cee4e8c6b38033053a0a8c6a681530e06061412491ae9a47532c016810b1a62348c99dc1531a99348e016810b021a34fc33b93a31ace00cc331829d0e0606ac29f47039a62197c33282f91b56083c6bf81bd0e0500b6013802d054a0a74a54951929960a8c33a830d29fa19dc9d18d671a4636d4a7f8db301d64ceaa8cd4cb054619d4186951929f953fe1518675061a36e4a7f951982b23532a7fc677128e16641ef8daca677532c020842d00ee00d400f86770cf217e431794ff222e1b743c3846308024ceaa7fc4530c8d4b1e33a92c69a470a8c69184c7095253f633a830d1a39348e013802d054a0a74691846f295352a406d4d238a0e15f469154f381d611948969116a93352642544d23a932348aa65c01f054a0a8ca2c54998cea52644bd850b14f5526633a86790a12143c5314d238952348c68b856b14cd51e62858a689b1f363c2db85b91bb9363e6c785b51b0951d633a830519c9516680f9444a89f43a423154458cea0c346725419882a503aa06c675060a36e292fc0370046497a858d0b11ff6501e00a83bca80b0c9c0d18320a5d74bac0f9507da0fa036a3d3c9f10f4e28ea9f2c061021604a29f0c3d30b514e6e22e8570895f122c28584aea72f14b48ad5371875e4eaa915c52d245546ae048809523554dae29684bea0fb03340648097012641f29a9c66b0cde173a9a0c03d20fd3aee75d8e48a67f19ac9cd51ad812a024c8d650c180da0394860533d8ede2bda99dc3b907d14cbe2fd85a8a60b17e48c752f3a8b24bf2972c24904fa0c9c0d180daa5b70fe42ab853ca56717fc14d952b015a0fe421352958cee4d2a920c67724813c8e1ca92fc90e319940178095003a0244791925f10e14a4607580e91b45450e8a185d08273040c09c4203837a080a947d46d14e5103e20792f30b41490612881f293b7490433c89daa48319dc33c944ea4730dbc182484d8eca1e62254c84d095125ee33c8a5892e705e4a0e484d82ba056c08e8189212e3372254c4a90cea253a254c84d0a0e19d433c84a912de25ec4b8897309564902254c679095225024d9d52b06dd12a64d9928f095212ac426923913754a3e28a89b3109a4a3c4e284a9095648e2947c5070956213492049b3909a141c33b86791366269c2558515137a49062aa865f0cc613ec86d8574a47319f440793e4a377454415a5089a112166a8cac1bd2327099c1005129a2a201fa87ec563090d43ae20c83b8a1b70f4c6e750bd8b0250ca610cb73065e30826a3c0eb21751dde6a98d5f1a92351c3bb8d5498e3035c3598447204526a6638851b1351416e28a8519137d2136426905aa12714644d9505b8cea19e44a18a570a3229ba426c5070cee21348498519128e17842ee894d20b62522849c507109a19d4501811f129d41d6241864ea0b7197c33083cd0b9e198c27d84550a0206a4359862120b641d2843c6210c9141d6038811d2396036a426c6770cc2197c33a86790d66198c4258a5b109a298c2f085dd14c229741e685010b9e13ec0d484550c42036c82dc4830c9e03e41f6504d8d320bfa813c3cd280d3f9e05282609fc74df401c4fd18cf20bdc17d81a728f644cc0a24fcba56a08b27ddd23926c13ebe17681429f3f089c1934f658bfa16aa065c0cb007139160d28e449ebb14b41dc4f5780ce3d5a5c9caa9167a086c5c94f5780d201b4703473b81d209940df8041046e0a4c39d81e89e2715a40db4f0586ca09a485e4797839a47fa35ec6870f2e1af2780c48b0d0e43542a385090f2d3bfe028951c9dbf016c91e4ebf8cfa4a6a756d2db0a423a6e03084bc9d1b11545504e858bf616c2736c41500b248f2732c10d022214fa342c5db0c1a1a143eb4e1f8cd25012705c1bb04591b0621f86c09bff010c1bb840726a62c0606f807c95ef064407786f495e70a141194af18cb61362575c52f0e9d2a2e5458a85152a176c5464ae9950a280c0f289e8957b4a4431e4a8b95162a0c2ef8a7e951717742f08a8a95430a2c314473f836e1c6439f4963a67e057c0a98ebc85cf085410882e720d9257e01e809a92bb041c09b495b8a760612497c10702d1243695a822a921302640c44903831e054c03c48fd86f210dc1df48fb807a445a479c443290923be3a087f691d30bc417283688e6306fc11b873091cb01540fb81f10bfa16a246fc0ef23290a060ea8281041d23669db805511ab031480f48d1822653f2467c05302512326225838307a11ffe84383bf0022005c3ff476d86fa2b4230ec76d0c39231622084350ad901ae034806b05a9230e2fc825a9183042c0a348bf834e052245ec78b275922e62ab94190a7922de29f8543089a0df45b09494916b03a414a807c916710bc23148ad8a1e) (ReplayFast.packedGroup 6 0x162455d4e2f8b1e40ca702c3cd2651318e2fc864e935b4dd44d685190a36318a649c09700e60a24a0f49a9a0b626a24d6d375135a324a6fdc473085526b69ba851718d5267e4cf89c3135a14244dc49a581ce4aea4d1d2f91346397c0ae8e049347055c0a88dfa933f267c94b89a4933f14544d1499b9336267c28a89a09c5319a433882f8958338bc71986b71c511f6e2ed85810fb5258e4b18ac0aa7b0af47fc45af8bfa16ba81bc669206d444e0839112aa770cac5b355398a1640d259cc32d16713fe69138c191c8a3fe2a9bc1ab0ac154d62ff80a6a88317fca2055318cde199c17b42af84fe190c157551d882a48f40119410a38303bc8e04e4780ba391a2a9c5690aa554660218d3e8277010c09d551785021f7412f48b186f222c2390c1bd008234fc0f587210db5457613f915c8407080ca7fc041211d53d68368210a9bf015c80f50b180aa441a7fdc431031e05542678ffb002242c27fdc155031e133c7fd54cb81ba01f2a37c1450286137c275946e837306440dc52ad83264ab20dcc3650371434607e90d08dd71c5c36b9458801f003c37552c5a58a04da0ffc2cf03fd08ce1918232a9531714a8b549983264072a3bc43f0b7a0efaa3ac2c1022e53d2868c27f21a1516607393fb82be445a9c2c72d214a1dbc36983bf001201fa9aec27129bd3fee7fd83bca6b31c0438b88dea58b40a4942c6d9224149ee21e927a8a0718bc281527b89a60f0a92fc5cd08a60f420a5c1a7029547d614484530c4d46be31b88b287370ddc1cd429188760a428bfc11528ed423e847807ca03b10cc80e516ba56a08ca8a6c06f01f2036a877c19104d21dc2875c08d04de1bba749d08f0409397622485730ac1383e1bf927a9b9306a40a24d5f808234fe075807c9a1f03c431b846498170a14227939107fe00dc8fc822c91e71044479487386620a62117c283046a08ba007c003001e21ca39fd0b706ca064439f4bdd8bee4bda5e5c5190a3631ba5d4c29d065a0cc45984ba7979630c419b8c04960f2c1c5d7833f17b92c1e19e833b174d2b067818e0f02ae3a4a4c1cba91815228e0ab815d02be3972450c8a111451c0ea2e922c8dff050434d84fe853b0cbc199832b158107669c78983065e25a209dc0eb22fe22ca025c153027500b601b81d91e420ee2014c67505460c346a68029005a19e4151804b059a51d4467829c854b0dd4939429d8546012c16680291aae51d2025c029054651140168679119e2c1c87582a31a1e34fc6e4829d0502438c6988d671a3a364c0dd806902061f94025808d0dfe0f741f186c31b5e0dd46d6429d960e43ac1518d3f1b92357c03980290cbe1994152829d0bf20be4a2c802100a2084412f86470c3e54341aa8702a1d701548724dc980520a941518dc92889357e68783d90c862c1c01486610cbe0a9414e82a30b9e084401094589a1f00b41518d0f0cf2233c6af50cd88a64332872c67722d14336a9885cd006e0f42583c0290546511458382a51b931f346ab4d5f8cea0c34a7e8db522b652626abd097031134fe33a830c9a1f00a415194449a0710c49c24b07960e19d4151830d005200b432f86650cf20a8c11a82fb28ea340c69891f5119e3472583c0290cbe19941518b0705f6425ca3a4b078cea0a8c18640298cea0a8c186802883d343bc19581e88053343c8ad8679005a2c1ca4082a31a9a53f40148d0f0ac653fc2bc91111a62063c0ac80e71fe2447a687cb07005200b433c82a30c5e3534073948129fa0564a4c8db529fe36cc88f8d0f0dba1bf43c38d3f0e5636da69fc6750cf214d488884c72a5e34c2687c0e700821b4c6878db502be447a687c77f0da6039c33a86790a6a445c39581531b6e13946984cfb85923472583c02900820a8c11a870501be4a145804a7f9bea376c2de8d8c8fa7018c1dc477781be1f4a382c675061a340a360c05d0cee19e46af43f5880622cc2f587810ee60fd222bd43508ad00a614e82a30052039c06f8d4521ca33ea014c7770d8200b433b8679053a0a8c11a80291ae237246ab90e5048e018c53f8d0b24be4d643e940298eee00b415182351a7e33fc0148d51160e3412014c67505461c1433b806303ee00a4123802d054629fc33b867924be0ee42008235030a1fa468787831b631b5c8904d0f8c5e1cac2318d0f085a06943814d5f86fa43aa6a4c03f276a34623bbc7771a7f0a8c1288cff8cea4fea3bbc2a30d821ddc021802d0c5e33fc6858cfd14fe445c36e87870e56343c459895b1a1122ce20188b299ff00b415182350cea4fec583c7e914ff19e40ac928b29f91dde33a8705861a3532360c0670cc2197c14e82a30c5e190c36087051a8a35446af90e5048e010c67d925f1a9209c453f8d5908ea0f64a0885cf1aaa4ae4203877694ff190c6af827119f6354428386431abe19dc33c823508ea11bca088b070e0635540c5843b080e4092382c6c10c86198432f829d054608d453f85d10b9e01cc222870308ea0f1c1ec87051ad6372c872815f0fd23412382c18b00ce010c67f824904a2358c6bc8d7304e250640af8d6f0e0a445a67fc67519fe07348f9805f28220c34a7e8db11a0605640e4c043039133fe11a8d7319fa057c3f44a7f80ce0a7453f80732572084495e80370376358c3218d7904e2023411a847508de50443818d6f031617ac21d90cc94ff)) (q (ReplayFast.packedGroup 6 0x30400d818923f246c40585593a14a1b4c8f7559188620ef2ac6c5df2b1906060588180ab1f17f48e64815886e2052ac6c67f0c0a4a4aac5c5fd231d4246848895c80cb148c0325589832606d2ac3c5230a5a033aa68c4bb276950c62958533019d4d962c094d0a51f0e3c912490d8b02176c2cd431f8ce60c7c48651fd8cde19ac33885d528624d4a8b5c28322d50ed62fd83b526c9046e08d8182a2d31d3c33385aca2cf18142f6c5ed0c7143a62c681cd0b553fde94789f89e2f1acc3234ed79e2e15ac7fb4ecf887e0f0a04fc42f080a1184874809e9d9317e48aa4cb18a5a13125cecffd0985032e5ce80ca933f26b44cf47518c0a2a4a386c70d1d9210e4767470d887a10dc76b434789564dd20cbc197068e0c5c3a8870d02d52f8618b8be0873b12ac026839c91cb19cc252c4a5094600e246ccfc30c6a3e1a46ac51514c1044602a901f018a4abc08881cd11aa171447248d59962236402a901f018a23549574cb180aa407c06292af022207342e388e49837306c1978b6c9943142c28a8a6691ab07349c581f6822301540e681f70222015405f901e8223169c0888289276e073402a806f2af20e9414491fc822301540e688d902222352644c4350c6a119246ac8d50421044634c811107c60f5c02a938b1912173c8b385ff0cda163c25f83b88223236465081110582073402a901f018a32c49574ca180aa407c02a81cd00de02fc6504cb1a4ee07da650d16d03ed3226644805522d132269c583d725e931a602d81f684db31a46588ca10a123222110cca7192e151c66041c5838a09b411052c582ae4b12ac2c66d27da560ea07853ca3fb01cc01c8211041e129493b51d3889e0ffa8d7c0f1235d44aeab891fd23a5209e04a8826a00f022c8954fff899a257214ac0e9052a47c22f6c4030bd93e567ff900727f13c467ca8f110aca3fca7f1c06f00a63f8a7cac5671fe53d0e02b83b8999f3fd43198f949987333c66a85db19853cfe6468517196539067208f4304723cfaaabc08d04ca1bba50cca11143214545064cc7998e555aabec5fd2afa543c8b65417872a505c71942e386e20b8c1b755818cd619bc2e8557f88ba18f26fbc1551bed55f62d4921d03de16c2a0ad50f28294e567148287272939be73795331d3955ee33794f4aaf319bc1609414aa131464a84534384e609bc79e406580ca4d0a5d3c33b0ef92c1e5838ba6a2d719ac332867122d5052e08a814aaaef19bc3358671256a4c9457985d097ef2dd41958bf6aaeb0cbc4ff556f831a55ba819c2c1206516160c685848dd7010c3754e5d835639720ffc27303fd3fee0778ffa8097063c0254d0381de340aa1bc687286d55ce0749120a8d300cca3448858b2a2212ab8c431233d525e12494969c5f1a5c71751f58b9a47d25d4c23517510abe07e82aea29302448a448fb81be23eaa96c2a311852c0601e8b00879f1a5c1e744e3889e4c420a8c15109c5134626584d0860f01cc183401d8062007264dc69d19353ab624a8eaca94701bca9650a781ce429a8f2c49d23c951ee160947aa8d3007ca514e1181d247ea040c15f010100960a88e10803b00740124c9b8cfa326a952c3af254911de15f94688147028c23b505f80be417aab7c0e1036925760ca895caadb10e42018569121e20943fc495f8472257aab5c06903361bcaab4c1a325054e563349394aacf049c09289deaacb0a1c10a4fbb872a14547dd53d1a7a21a929fec54527714cce2a39332866f0cdc9fe5535aa6a1ad283ac2a70bea41d2ab1c133067d558614493b6aabf029407f555d87de461c1f6433f867e0ae4409553f8b124ca4a9f85ceaab706c428b856eaa7f0a24a9f55598416077a9fec2b920a5496692c836ca5274a4c35050198d2e0f349fe4aef8d622bbc3a74b898a262e22665d0190a79331e6638ccb0c2a3342663c6070c1a331aaabcccf19aa181466955558d2e14023fec19303221ff2aa9c55f2921554623f8534937731b428c89baaa9f18343ed554d8a02042c833554b842a0a1c19054f585f20bec14394f4aa930d5c7ce55479df63a9c0a98e1a92a70cbc4a955458862118a9e5c51b20c14dfea9885d0a663143c99852cb83e607dc2fc910e805711540d581852796062401592cb26fe3a3404990490cf20434467848301fd54fe22a8628a6ff0a2c0d5818506be00ac96581ab030a4f2c0c4810d0126115429c95410d6a1a64a9f867305b24dfc746547f865628b2831c32b144d27a6a3f89e8805700ac0c440758a5a04a2015c07500de00ac14584550c52418c35a863f0bea17dcaa1d30b07d10d7e0bc835eaa831154a57553f93be477c029863f0c8203fa8f4c43123d1507e0c781b4a7970a2c0d5818502f20d6a965d2cb234942c60ad91888b0b05642c250a782b2429a3ffc3ab1d091e6e21887fe8da3181c3684799848e42c228ec51d0f321e6c3b28717077a02e405a81b4a6eb10f42b384cb077a213428e53518b3201fc9a8839c8dd71bac0e3508d82b6237c8469188826b041409a534f88720fca69fcd3f08624d3a97cc18500b2060a8fbd1f705694aee37894af06414a5e2fc91cc97bb05e499692a9030921f62ac9490907b17e45ee48078d0e50dc43e91bd100e053441e505b88ba18e232cc7b70e8e19642ce5033a83a499c1a48113257a0bfa72fc5f9279538ce1ca859a9577) (ReplayFast.packedGroup 6 0xc1e1e6830708de187c22b4307860e141c15e83cd0d321a741868ba71d924214178849d0a09421610682bd0d324b34916814109be036ca5484830d66193c01493ae9d9308341e68699259a4fbc33695b5245e0bc406d84830c9a40049d74ba78d3a0c3434c85d305ee180c19a9586860f0af41e692cd284e13f49f68663028256b4178832104160c1c06586c78906502a242d5692b822e9c310861f0c0611fc2b186990c5e1a741869085041643342e294fb0a8a12142838bdb291a5434a8a86c70b763b24a1e46c79a9a36ac6d78db31b26064403680ef08621194046826f0d8d523615e8851035652348a4802aa91b11fc764864f045a1acc3398539064d121623f92cd07da502c80f80c309091a0633e8680a10b1a741869569174e1884ae0948d057a0b04a7d951505ea06a484254fba9f655a2ae2c32f13ed523634e830d2ad22e9c30195c10d320bdc17d833511a2069c0a28035022e53ec2a18ad1291a141cac3d0092a0728141978a44a9f711fc2bc5465a00251925d3d569107617e423f864d29f24264a128699259a561c1069149229a2e9c2e783e90b1e4c2c0c44ba7aad220ec23f8f170bf21934ac385790a8a456c283820b2b821a642e394fb057a2e9c14e89f0974f2e9ca1e46818d0229c25d3cba72a0553ee84c80270d3a0c3433982f929f614e4a325587aad220ec2fc869d061a11fc32694f92b821a6496695810ba254c417d958711a246fcae1c0f503095706293915aab7f06942a14485890a15f2adec30d05f206a40134851857a2142634c25b18d20972addc05d031156e60149098ab6f0d5480080a6ab6b19b42e3850486b317dc1ac55af865e2812a2fc679092a56bc186945eab5f17342e2955505de4bfaa2fd2cd2b5e06ac1ad923b2506517aad9c20b1c5e1254966813f2b633a6c01c53878ba656049c34e9b9d3612faad7c69905ee0bd427a933eab5b19b42789512ab57417c26155a980c60fa24ddc9bb12de144c5b249bb8a1614644b849af9376142c28989aeab4f187c1e585d2ab3b06ac06d5569aad21784ace869d24c60cac4b98a2cab4b0fc460c55a390ca15f2ad0c45504fe036aaced5690bc255f634e957d1481487e338910b19230ec490f49c1ab3a324428989c0ab3b146c28789b6ab331554a1555958afa15dc2ac8864934f144c28589a6980b0cac60255878d3209f413f937e88ef14b423b83a3244921464288322aafb0cbc93144778a5a19e424b83a908ee049c89e52db8aae14f496d857907fa5042967d2cd0cf24eac44483b107464a0c8a543a98cf2125c23b84c307620ea41d194690071207e2a392cf0f16207aab4d5690d3a289c1959262aaf3289c1948a3a8037049400d556992e61a749319567865e28eaa95cc2d248e30c2a83c6990ba2544c1e58628a8f751eca6c54ab86a2036aa4ac5470a1e2f6a46cc8d91f71505633e94150afa0cd422c959906dd523e5b091a4a28317dc8a045218a42471aa46c4790af951761b8836d1cd249840d581a30af250a40c292f9247951261849254a86302bc0c248138266204a94ec1e12539495696692550aed5056ad1931e84634ad411853e3a52e029a94ec38f25394f3e1848370a6c3096c12f932b81ea0ac2993c1d3279d2e760d181828d9f4c9c36793308037006c5ce48278036209a472c01b11c9129600d84a48197006c065505f8036417a972c01b2af94b7e00d9414a567006cabc52838036559a92cc01b2ad1495600d925893bf006c4ef4b7780362dda825c01b209542ce00d90b29c8f006c7234e0f8036383a410c01b1041434600d90d08e07006c381521d80364b928f2c01b256526ce00d89b29767006c5d951a78036487283ec01b20f931c600d8c70912b006c44a51a5803652aa8bfc01b2a5522de00d88b682eb006c0ba516d803647928afc01b291d452e00d950696c3006c5b0513d80365122056c01b0159442e00d945ca1cf006c89e50498036523281bc01b2929408e00d916ca01b006c94150018036452a242c01b09093ff600d91a4964b006c8d348cb8036457a436c01b2091219e00d902281b7006c06d48658036403201cc01b0071218600d8ffc90bb006c800485ba3f22212428c8d105f1212e8088884907f150425194109073495431c440b8b021a2c205482d85c222fa404c6571c6519ee2ff918e8ca70e547dd86510ca64b7c2cd42e3a8864d82098c5190261087e2ff80af04bd04c6a2193e281a319ec60c40cf8ce23062060c01b105a489c11384a480e3011c11e81bf0136439c10f406f84162c92032c10b0289009e8bf81448037030403288ab1012009c425801b10a1009e03280cf0e9e1a4406085770afa151422c847f206e217443688650d0a216a00dc0cf00e201bc013801b094e143446540cfa8620192060c06520a2033a039c3750731019606080cf018201cc013801b00ca04a2060c13110964cac43382e301a203049cb8865055a4a5442d88610bc220c4436413180e6009c00d84a7025101ce404813105c64cac039807106ce20fc41c8665221520fe171865f1073034406081892b2a567435a42e380e201bc171880912c62024013801b2b0e04a409842e390720c2499582e32b4220faad1c5450aed5686995807300e20af41a482feab3f48cc0f9559d84aa0ab2acdc153029a3362accc28d1579565e2999064ab2b))) (q (q (ReplayFast.packedGroup 6 0xb5c71343a99f320b5c70e435b9c460b5c7d642918b220a42183d2cd07510a46105806f202e077a041c351069e1e72007c69d2ad2003c4b192cd0982187c04183070356003cab484c10d3a258c04192cd0c3e0c1c0d4830d0d320a4417a82f9219a4b3490f83a9074643841f4430788ee1582148d569001e130431f91cc810755a400784c10c42187c30186790d324b3414883350c4a0c1c1ad820b0b8a0bac041835529522184a0585070d8d020e33c92cd01b619cc43083b101060fa21adc307259a55a4007869d12c613043108291061a544c9ce85910b1e069c0a2835b003e457a183d2cd2ad21a64007869d12c6130430f862105220c341e390cd0b860c1ca3891bf243e0bea183c2bd1fa10a46007849729221a74ab4800f12c6130434c830d0b8e214430185c5219a189424b83e70a0e0a44966861f0c4215e4105950d0c5e036c4d280dd17c607cc8048bdb292a3fdc18349a5a59a40045e043e78cf24b341f3940b07462eca312d5690982188400792cd0f3a125ca4845c78d3a003c1868699259a0bdc99f83c7243d130634e830d2ad2003c4b186990982189432685c703564e5c4d285cf0cda06aca9e90f0934b0f2c2b046258d324b3423f846f2a6e2e9c2b0820b092e06a4a8d82f90b9e0b041e383d92b611306ab484c101b2031c237862489831a74ab4800f12c60c342e384c1041a31bc2bc89a52ad2193496695b706b531be2e39569001e1a744b1830d09820834966879d134b068c9c044c18d324b342e885d32b0219b42c882fb11a2069c0a2810b09821934a3290f089834c741e984c08b8f1a74ab4800f12c60c3434c92cd0b8e4d4c2e782f911a24a0c0c145c78d3a0c344d2800f259a082c1e385c70d321a74ab48963061a31ba650c67910c22eca637c679243e19cc17c886111a24be24d2c69926fd258e24a8523061a509c4b1862128bd258e24a8523284e0f34aaa95b3270d1a06340845908fe066c5ed903b14f91f9608883e88f3b11bc24180da8e5b48dc4004485a10a1932183cf271e3a3bdc80e8f28833732840cd42ef8f3a31ba0cdca570a1e2962065c3291669003eab48307001e151424286992ad21a7416692cd0fca032c4cf85350e5a19bc17782db05d63af42b080c3034a3bb40458107134a3ee45e882db1e0603bc1758f9d05de3af40cd82cd078e43348858fc3086a09dc8578963029a014c73d49a59f3a3af40cd89a50b9e180c3218bdb277e29124d2cf031d7a0f6c1e98e2112c626947d2472d890a1a740658535133e1f9400795691b261cb41868db52a6e1a64ade4d93890a1a7406587e5041a003c34c9569259a120ca9b80db035243ca065c7e5001e15141e680cb0ce20af417793532aaa180c2838bdb17c52f062fc8c6881970f343f2800f090a1a64ab48bc10196173c717820d0d321a74966830d05f212746c990849c5f0834966814109de139406d908501f21cca065c00f259a1f9410695691782171432680cb090a1a6434e830d05f2364eadb951497831f94106800f0d3255a434e92cd0906036c0a081ab21e51f9600784850d3a1f94a9b8ba78ac206a45e047e5aad21a6434e92cd079a174ca89933f0c42157c06d84831746032e1e692cd027e1394a0589de801f121434c95690d3a032c29a800f08de187c1e595a70e5a173a26cc3ef212e10aa148ca71146e402419d8a22801f032c34084850d3a267c35187eb0f2a14d41868fbf001e3ee42198db50b664b3426c8291057a55dc17782eb1ede3af47ce808d04de066c3f290cd07da502c7d590972216392c1b990c08fcb52945f14291aad21cb41058db50d324b3414890cd28162392148c6991b6a55a439686730912082c7dc8fbf0c5e0b3496685cf07760f1c14882f11d7a3c0c39587830e021f9473d937d1fc64ed41f7472d8b8e17141f6940b205e193226cc4850d3a032c29a830d001e267c7dc8db51f7e55a434c85b30c5e0b347a784d928f60af4abb8f6f040e1cb43c3872b1e05136634c866d0cde0bec468853e88af0d4c5d342918d021a6417c94a502561364538400faad2032c34084850d3a267c35187f50f6214d41868fbf090611d422c86990c5e4b3422b8291001e083499280db1ede364c32190cd1f0e3eac71782ef05d63af47ce84d314e228dc19d83650ae22fd2717c69d133e14d41868db50ce6403c41f4d939f86173ca078fb50bd62f7c4ff400f890611d434c85b3259a1744a898f4f0c42190c1ed940f01b63e1c7108fb5031603a41338439001d0a462d9866f0b1e50447da843905224c942e385c51ede3eac7e182710bd6187447e42918d3216cc17b82fb1e9e23440d3911d1dda43c49118fc303323e1c1488f6e88af1a6422b820d10a22e9e1aa80da88af0af417b82fb06a646fa065d56901960c1e06c80c708de187c31240cb879a1a6422b80cb0ce20bbc28240cb88ae082cab48307174e171434e830d041a0f340658e2f093a082ca86820d0c5e4b34917835b01b60374a548dab1b6e36bc6d98d931a9a40760cf806d011a09bc80e5085a9523b26359864e9c5f141c301869d061a55a4966848301b6050491683350d8f40245f140cb879a4b34a1384fd0cc6050406586c701b52e9e22b820b041a55a41e693d3259a38bc9f780390cda48bc06d8483010619341f49149276a062222bc3cd267e544c9f68507174d) (ReplayFast.packedGroup 6 0xd6a456d26706b51f9654785df152d13063ff85ad0b1a08441dbc0c501b2121a160c4d9001e1a642c484c1075e16b44eb800f09b20edc2608589075e16b43f286990cee0fa41e583c7115a1744550867105822692456c00f09820ebc1db83e9078e16242d692cd0416514c65044c189b2003c51883b30982407c1eb88ac8983003c33b84d90b120edc3f292cd14620ecc1d2910b0d3a14d41f683cb09821a642e88aa18d325484550802720991306007867714620ecc9668589074a442c34c84c09463003c26c83b70fca162434c869d0b5a14d41f789d780aa407c08891df0ba11f962c48699259a0f34994820b0fca408ca9f93d28fcb1f942d649a787aa54fa4d2c677259a56aa4b1c4f11c5123a615e835a913b162434c90e900de114c99443b7801e162426c83b7113a17f49f593e1090e22b68ef938a913b003c1db858909b24fac24380c523be03dca83938b07a616b48678188876f1114224938a85f7007c1db82fb074e19dc96685a90cda199cad54867aa62069c17c48518a2a142c625483da59a408c8d385a890774b341ad92e50e6f00d4a34464d94720cbc4fc4641961e0ccc5cb463f84224ac4a354625827e0bfa2e3c5c714b2146c4a045c78a2a2d4a2e2c58d042254c22ddcb470b570ca459b450584f6096a26cd233001d130610588e485f319bc17c42fba59a16c42d583b7234d0be633382fb05f243a4a5c43e7934e424c63243a9865e2d32041c3a32279003e0078083098228ecab483a908fe0f9c8fc90568983003cab483a908fe1304041885b07cf3c5c764802923650ea600783a914e60f9c18384c120b20cd4456877d29ae29a21d4c00f060e0f9c26085dd29ce25249e587eb200a416419a877d29ae0ea2260c083001e1216abc85dd14510f9e1e785dd29ce146c4a443cf928e146c53942eb85d629cc2a38a6885d7539c2a382ea875b0f3ca7383ad20750f3e539903b0a2a296a1d6c5dd29ce145452e408381060d24a0e9267001e55a496683ad08fe0f3c2bc817108aa412a1e7c47f1cbe0d64326829f054e08b4ae08021006e407c9cb85790772470c1f443ad875a020c007860307ce115422791e3079d0f9e3789266875b55a404192ef014d0c1e1838a86810755a4966808307590f3e1e794e7060e525417543cf950e29a4a4a8a72875b55a490b835a8107020c72f835a8753539c18390d505d50c1e2ee8a8e85d71774535429182e64bda0bec49d2aa503fe4d485dd1796251a007d569001e05f407f847f24ce50741a482bd0d32397c81e83cf05fd03fe0be956908fe55a40be85790afa151428380ff0186069441e883b0c062f6c16c40ff801e55a40be80ff05d60a449fb830727ee0a442bc92cd075221b43269469290200aa1d4d2cd018e114443383a9021a20f2183c579259a0dbc825902d08a2550a175d569272e05f2148d2cd06b2450430f886c82fb003cab484c12ad205f423a956902fa17dc007864f0c8e0a9c30f830706a216ec3328291028241342e683e68523003cab48e5f02fa17dc323861f0c9e0a9c183946106a207cc34e829082fb03fc0be82eb27ee51a40b9948a85d705f4175800f06a255a433c864506dd0bae07f817d21c20bac1e692cf07d243d41d442eb81fe05f4870869d075a14d417590f507dd0eb600795691cbe05f406180ff024e02c40b9818482fb55a4007848501fe05f41e692cf27ee51a41d4d3b5119e0fa20bec0ff0d3a05f429a82eb021a43d41f7909703090bae9da88cf07dd05f607f95690d324b340be85610c3e0f2c94185ce82fb55a400780ff0d324b3424b8e6524360514a079283239a173ca89864105d60ea207fd56901fe11d40be4307a59a21b484380da82fb55a407f85f7001e4b34882864f0c8e0a9c30f80db02fa15642bc417d801e55a407f85f7220a193c15392cd0c8e187c06d830702fa5072183c00f2ad203fc2fb864f054e1a741838e5f0c8e07cc30f9105259a036c1a88291079a0f9a148c699259a14d45e883c7219a13641d6910b05220bfc09e80388983029c1a49216890b4b34041848481ff55a400780ff259a020c24281730305121623792cd20950f9e24e855f245d0f3e4688555286a475207fc0ff22ca55a400780ff0afa141c18392cd079e0f2c2bc85450ab221b4326860317b629945388951121628121adc35b06560ccc4eb40ff87ce03fc6ab83ee87cf1a741838535079a0f3e07f8d5707d10d6e4f7832d13a503fe1ad857d2ad2003c1ad83e301fd0b66518832b140903fe34c92cd0af215642ab886d0c9a3b241b783711ffa0b6407f837f00ba3d721adc307001e55a4966835b07ce12141e6849d0e6615742af95551e8621b447483ce890b11dc5e883c707960ee42b081a52a4511de061889c87cf0d6c1f383cd28550f9e1ad83072ad2003c96683e7078e0f2c1eb83b900ba11dc1a8834f10da03fc06d4477860e0d6c1f383cb08ee0f1c1dc940f090a2344a9144858d320bfc338853c88ef55a4007940f259a4334326886d02e615021f3c3ed1e86128c1be853c86b71a741838535093a0f5487a9569001e4b341ad91110aba157c43683a905d60f3cadd83b885d70bac24243a98e6e0dac16d848486b755a4007869d060e14d424e84c707c60f5472f86990b6614148f1837d07fe0ee430f95a700760bc417294e31f360d6c1d486b71f62)) (q (ReplayFast.packedGroup 6 0x15426c800f0d3a01bc5d3818705f22c3c28c811f076a15fc31187ff0fca0cd41d585a319361a8c3f6878b0f9216940f0820d0bde08642e2926710ce16c22d2c6a30fda1e2c3a393e90595168e33386770a4e3f0c748830d06de15dc2be9295205a2d4c35a82ff0b4613d41f543ab87561ffa1dac4d900de2e9c17c8b0f023e146400783b5193617ec2fe87e5066a16922fdc6a30fda1e2c2d485c5871e12d22d2d05906b50ed600781870cee4bfa1d5d1470c0e1c0a17cca5d0bbe2982106c2f9174d07c6530850b14d9061e00792cd057e0af443392b280df015426c800f259a1a642c483b500de17f42d3907113ae2e040c3805b221607c410582de830f015400783b500de169c26c86990b12275c5c085fd030e23a410682df8b121a6433b93290ba20f2c550420d801e01bc2fe88e905be40f44d2418780aa003c1da806f0b4e136434c858913ae2e042fe9201251619dc2d2927728f608341d59231030e500c4688e288757015400783b500de169c26c86990b12275c5c0800f00de17f434c85890cee0eaca3d45a5801e01bc2fe88e880df1a641da800f25ea018c33b92cd074a442c2c484d900de543c47244a186562882037d2f500c6162434c867703e243a4037889d26520f3455043b5801e1a6402a84d905810eae81e88ac8583531c16083df298e15f44d3857885eb30a450042c1a98e15f42bb83d32a7d015626c82c1161e015428d94b680ab003c17a8055075604441d79371076a12821d5c4d90582003c02a83af05ea1a7451e85ad0a0e148c33684c30b8a1f94186902d2765015617a85fb00aa136416088d5001e407c8b180c5018e03ec315881d07560f8c2d286250bbe333c53a845d1499169696682f50bf60154007881d074a169433b914a903b0bd42fd8055203e03148b190970222136416088d5001e1f9419a881d10ce4fc412e835a85f30cbc17c45fb907a0bd426c82c10bf60f8c1f0800f0766235480f80f90c463f0c46c9146974f27f42ef8a0085eb1364160800f05ea141c46a83af147a4dc48bc8037179528f62d6866d0979235626085df1351130646a8a7885f328f452042f5801e0be41d784c105ea0ed491a44a1801e136416083af0fca0cd425085a9098619a433882ff11a20c8c43344a1801e0ebc9b143b580be003c16084d9259a1f9419a83b50b5217f48389107221626921dac66f0cce2f048d342f589b20b0417a869d061a4af493384a085eb130400784d905820be41d79371076a312c00782c109b20ebc9b883b505ea2e9c70f84c285eb1364160800f259a017c2e285a90bfa41c4900910b174e0bd485c88d101864bda625c1cd1796312c10843b5a65e17141da44c1801e136416082f9075e1a742d685b10cda19bc33385fd09864dc42e2830d09822e9c17f810b028a0dbc637c0d518cb030c15644c18b5a162c336867709820b9c1f480d907a11716333866f0cda19dca7a810b028a03540d385c4961f25242ef894c947b177c51e462594f228044a68c6514c112864b185df14510be617c84a10582003c9668625161e029c40e950f03de0e940ba4b0f89b22e9a40ec2bd001e4b3405385fd2a1e07bc2d48bcb103a199c17f462589b20b043ff82f9001e4b3458783b3074a16942d3910b18de2e9c34d84a1001e4b341ad862525bd31be6378a5914ae299463f949498df28a42ef8a7914022534632c6cf14d92c3e26c82c1174e0b0417c84a10d3a003c96688670b5219bc333858b05fe0d6c0f78b0f234d1ffe3ff8a90989703641db91c89783042c17f4ba7866a1f9217cc2f9107b1a74186800f05822e9c5e083b3014e17f4a878f65107a199c8194bc18b6217f40534ba7801e2e5e33b86b510cf17f41ad47e58fca40248a386070fff177c54447038bbe2a3a17cc2c1001e17ec1d98703014e17f4a878f65107a19b417c813f2a791c0e25082c1001e17ec1d292cd0766442c381869d06b617f4a878f65107a219c17c810b027e044c29a87ff21e2488c12d47ff86c239ec7108eed12223c0a381c00f2a620bdc17a8f650d362344191835a8bf7003c2d885fd13451286160800f0cee1a7496685fb0ffe073410880d90e06169481184a1174d1c0e38182c103ae4af43ff81cd04220364a5c92b90bf60fbc1f482c1001e2f2c1e884dd09c22e5cac14963a8fe2802381c2c10ffe0734a5c869d001e17ec5e082c10ffe073410880d9297217ec1f783e90582003c33b92cd17960f4434d896309d253d438182bd03de0d6a5e5c035004641c42fe883c8fff1ffc00782c1257a1a74186926706b617f4a8785058a0a08423ffc00f05821ffca5c950f1347029c1ad47ff801e0b042fd92bd0d3a4b343ff83b3074a442c4d18bc1a59a0ecc1d2910b0422408c06c8ba7027e48b25d3c5352ab91ffe1f783e90b5a14d4274951a8bf70b0495e84d90bf6075c16f87ff25724abc1db8b97a5da26923ffc2df0582075c95e84d9001e1ffc1db82111347543c4d245fb89b20b0400785fb07560edc108858d039a17ec26c82c107be4b3400783b3074a442c1d592bd1eca48f45a98e3d172e52e41788033276a268c49a4b9786420dac8a98f9c96a709ec518c0fd055917ee16084d9001e1a7496684c1039a084406280d9090e17ec99792b30b160be45188b0f827e50ea518c00f05820734a5c92bd259a469c0f789a58642) (q (ReplayFast.packedGroup 6 0x3c4644492381be257a2a9c4330aa52456336853e8fcb03bc3f247cf81de1f3a474c0e723d1033606380cc86330c648b5414b85da052a472c06d2321236603390aa87eb10bc1fa48b7a7ae22da46ac06724f922c602093508f43024490e419983321e82456c04323ed04d60ae8134907703b48774815832647022a9c1930aa51cfe076873e82eb524c0ba47e5886246823e7c1931e25072e13781ca819b03346384757865225a2392c885053917ce10f85f323c11b1e5c88b27171a171c5a545a5a53e27fa2c3c06107710e9e3ab849d16ed0bee249858685f3141c2be899e841b04cc5789052835b2c1ca95402d805a06b4106950f0bfa1b1c5d382fb0b4a0bac34182f9074e25322d2cba7001e177c50a868314ba2c3c1d3c11f0a3216943e7872485f74b341d783a705f6006c01c47258fca0bac17c872512991f9600785df142a2c3c52e87258d06146483546c7835a08342fe92cd0d8d126e5b6832b17dd083610681ad005a003c34e835b09362e9c19987248f370cb41998b3e8937029c2d1830909351c964f385df13c508360d6802d259a0834367c9d9294108362fe820d0d8f16249f592f525be0e94a344625a4da062208dc67326fa046a1d4c3a928c62d320d6c02d035a1894363869d001e168c53092630612253492a890b0a4e29b2363c02d0c4a55f2340c995065e25e2312c1ad005a003c34e85e124c60cbc1958a3b144e249453485a314b6242c4a345a38a5a5122242c52d090a2e221e7d4ed175d06b601681ad05d606b43404055814e01520d6c02d0d3a2a2c341802d0d3a16cc93182b706560f3c4a68a790a36406c3f5874b0b4629b4367813320a6298416a8273145a4ff40d645a38d06003c1ae8a610b462a0a1e7c69d005a498c19582b70b661a0c2f08a73128e0f3c513901b0fd61d2c3638a690d9e04cc8298a5b05aa4ee413986248d8f17844a3901b0fd640141958a2715021b1c54346258a8a06b635187f50f621fac3ca903b0ade136c07781ad0f35015602a86248d8f4a642a28aec8d0317840078a128c8f146c4a346218c0e50da2c3c74b0266414c16a81bd04e6080439286c30b0e124436243ad8a4e0eb22e3c6071f290a4606182908b8b33042ee8ccc8b63248c906891e8a174c544ff449ba7d60dc424d8fc5157649a40c48185021a04a224dd50b0567126412882b2890b051c460849b097d11be45f836c875b12742aa942686af533c3238307851205ea177c5150a162dca175c00f142d0b0e3038cb883370f34a878589299a191a0bdc4490c5104461d794c08147099c45a402d805a4a5c01680a308ea044401491b08223318c01640a3805a17e405180290d69028e0168c63005a003c34e94eb08fe00b496680a325ca00d423783ff001e1a74182819b0222171c01692cd25ca180c007846f090600b49668bcd295e05ec35187eb200a17145f14111a59a00b423780a325ca044401a83ff001e1a74182847f0336543c10985c7058620ec16288d4858753041e983df1f563ed47e18f4f11623caa0cdd50f0cee11fc2fc800f0b661624a2b94c327c20f841ef91fd10ba19cc34b82c30c8652a40cd8fab1f6a38847c388151e9d0b0e2fc800f0b61028e016800f0d3a53ac237847f08b200b496680a3058640040078bcd060e0eb40be82ea858711fc05180ff0222180c237802d0bf21bc4a5782c3296631a2088c02d0bf21922051c02d014600a432240a3805a11bc24192cd0222180c31080db02fa028c2a2868085871f94363411188fe17e4007811103360f3417741118c5e17e423f800f0d3a0c144568111046a0b0c3f28357090a3e0470e8fa107be09ac14a8f96858704442378483046a18bc9668499259607dc1268037058607341dc9405263a036c7c38e211f4a098c14a48ad846a003c12d8281263a174c1e683d307b6066c456411187b604442e948d5a002091ca02417b806a007c8d29037044a05ec06d48ad9f863e1c7d28e2104d60a5244ed4350a81164633291fc890b003c3f2954885df4fbc2e98591050231a2154cc8f05dd00b6919802d060e2274154802d090922764d1847f001e15e42be85450a0e1a745864867a81e23cc1f5483f990214644e5483d99021454655402d805a4e5c4d1461f814e0a721d0d0cb159d0d7634b83cd0a461254aa6888881471e740b9883f292100b691989a3005a141c8ad402d9346003c34e830903e6028c016835986b60aa64428adc805b11fc9668371107a0f2cad390e32272008401640a3801e1a74184847f259a17dc1ac892b220a180c30f85790a8a20f484c82a906ba2f6c83480a307422f8c8249336907b0db4a2e82a716c120765e38515177900b601683e8853b0a745d48f6915391f9600787e5224d1ffe02f80388fcb003c50e47dd97ea144c4c34703872a3042323c6971c091896556832d167d17ee19e92468bdf0b2483545c5943a1aea2d8c6490fba191c1e985d28b47047c28c86a30b4a1fb42cc878b268d15fe4f0833313f514160858dc889b34af4282449980b60ed602f818885bf4754a079598830f2aa419680a7167901be199832b014e2b2202ac3330656029c566400f801e0154037818705be48ac1d7852d25ba12648bc83ab8afa120488c42df801e13640378055030e0eac2fe922b075e4b74a638671219e0b7a1d5c915001d061e9b8800e80df) (ReplayFast.packedGroup 6 0x2d942878b6680d7125ca4e93808037006c168801b00d61464414819b003627fc197806b0a0e125425e838f00360d749b88c33120230b20cdc06b0a26006caba8c248037076400d819a83b301ac28c8513003600b40ec820d00364e32106c02d00d6006c289851903b208349b88336841b01ac016801b0a26146428d81d9041a0ec4290838f065e0f3c75f8b2e8763144c19bc32f16450a3e1c7811d098908365e18bbf06ba4eac58a8bc483b32eb45d5835d27562f341c783af25362eba00dc01b03b106b614781f0803701ac28c81ad003652b20d6c1ad03b3006c19b820c835b07649b8806b0036144c0d6832f06622a8a0d6c1d900d6144c00d937103590766341802d03b21a843f590050fda1edc1d883bb0a420e3c97e832f17220d749fc861517150eee03585070a26142c0ec43b18036187a0ecc06b0a36144c00d802d15ae1a0c35087ed0f6e06b4290838f25fa2b720d6cb4706662b5200dc68300d6141c01681ad0d421fac80281d900360ec44dd897d110e4fe42a286030c2a40644bb43b1865e06b200dc683005a1a843f59005065e20441d88975003625e42fd897c876300b428383ba83b301ac0d6832903b214641d885bb065e2cd22ddc32f124a26ea1d8c51b0a3207b61978b6683b301ac28981ad0a0e0ec40ec937103da0cbc44c41ed875e48ac96e81270cda22540f685ae83b34dc40ec43b180d6144c341802d035a1a843f687b70a0e0ec42dd92970a1614841ae838f065e4bf45c893d925b22cea2ddc02d00d606b41d885130d061a843f590050fda1f243db85070a161484756835d071e0e8c00e832f25fa41245c8926f1715142e341802d065e2dd41ddd28f25350ec628d86830d421fb43db850703b2125425e838f065e4bf45bf41d9865e526a0d6c1ad03b206b4035869d0762262c4cb8515124a263a1d8c1ad12d60adc341806b005a0ec4ac783bb13210ec64c7850f131a4dc49d5945b132106b6035851907622f640358513035a4dc451b41ad876216ec341802d0a164a5c35083bb0fd640140d645bb856e1d1a0d6c1ad185d142e1d8806b0a362d221d8c06b0a3228d4035851b0a261a0c0168a3913e228dc15b93710d420eec6118521076230c21ddc6a10fda160c94d87e3071e2372168d575132507d602f81f480d701ac4ff832f05a10bee19989fe85a301ac51f419b92fe0cbc4b3406b833601ac19789ec83372824035c06b03360bec16843378662254a17dc5c7065e25f2168c06b108a08364ab833312d5066e03582fb0d0101ae2dd86c705f62ca42dd806b05f600b4341869f0fd61e543a59005065e142c5d08589110e3e542a28603041a066c5bc420d867a0cdc099820d167e0b441dd81fd283516ee2dd8757108a27c41998ad312160a744928ad4908b4a54035475780d619dc9a5861e8b7716ec17d89690d8f171cad745bb85f601ac2dd802d0d061a7c3f590050fe61b34420884513e20ccc50e8a448b772d44199958f15bd0d6639b94e480d70bec0358359065e1b1a242d2fd071e4ea21acc06b06b200b434e830b0bde12143ab85bb0e491d5e341832f0ead25a61978a00890b1a0c34f87ed0f6e4bf41c7832f0a4212144fb48dd89124b721acc06b06b217be197893686b301ac17d802d0d061a7c3fa87b10fda1f241ac45bb8d061a7c3f687c9065e272c4fd4359805a0cbc30f864d140227ec0d889cb273627ca035c2fb005a1a0c34f87ed0f6e26543f986cd0f921fac49e8a41108a28ec4f8858325ae4bf44e581e7147a28cc8b3806a85f748cc17d41ef824e04948d3401b82224b941d7950f03de006a17dc5bb05f60d642f78aa712ea2da401686830d3e1fac3ca874b12d22dd446e8aa116fd237601686830d3e1fd43d888dd2ab525a64ba8969091604cc26b8545286a20da46ed4d727910d6694b83588bdf0cbc17d45bb86b20bec2f7832f0b762a8401686830d3e1fb43e489cb12da0ca446e8a9d155125b64b782e312d92aa65b382e316b52a7601686830362535c81c48dd966a0b8c599475793ea0b8c4f945ef8b7600b4341869f0fda1edc97e838f275516ee17d802d0d061a7c3f5874b0fda17bc19785bb11ba22143ab48dd8d3e1fcc34e85f9153a55448fc8029261a210a2ddc5bb16c91d5e3ab833713dd17be94b872485f700b4341869f0fda1edc4ca82fb155217bc60b8aa90d061a7c618957927560ec646e87eb200a1fb43e4835d07460ec4615904924dd2aa6341869f0fda1edc4ca87c90b064b5c97e81e1071e17cc51e4aa18a4e2a7696391f8947b4bf41c78683275628d41718a32932b2b643d392d685f717e434189951322473417d49958bf200b434f87ed0f921e2c3db92d7139647344ca8b47168654e45a24995859228d42578a3685f72654611406b8b061d2c34182b7244201ac17d8a36943b181c58b93bb2906224644886388a17142c9fc8ba08e8f0ae459845ef805a1a0c34f87ed0f921e2c3a38991094e2d2c15b811f059617bcabc81e120aa0e3c94c849d02f2306432b85f315a24fdc0c149d98c0a416a4ebc1af20f5272e809858325e607841c785f28b771f2401690130b064bcca2181e1071e2d642f988850b75269e81f88c1030506060a4903f1182030c0c04995982e242c5a5498790c2089c990496992ea0cdc59d41c981be0722060d2e90181194e28a865292bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b4242811b0546083433e8470890b06b4151806f20c506b608d85f9035911c61958978876343743f590050fe61b3433e8a51149e2124423924717322c4c303889085231edc14843a98d062ef2151c2a314090d268e683491322499a1d3c527076225d41a5836e86a739142b042a3805a0ea486e87ed0fe61edc3e486cd05460d4c4ff92fd25ae013c1d384a708e22d7c3038839173d11c686e87ed0f6e4bf43e485830fe61b341d98a00874f43743f687b70fe61b3425689f286a70a8c1d490dd0fda1edc1d38353090a27fa1d3c2a3074e2d7a1a9d0dd0fda1edc4ff8f23139d0a8e08d83a921ba13043f9420daa5a0a8c1a9836f066a0a0c1a8931f041a15142388578898313044ff44ad9e4612b4a5e8b66898317e41519413108512b65c2865316d90ece30385ec875301bc4fd43a7906227fa1abcbfb297a2ffa1aad4bd13fd0d4e34e94ea866f029c1d042e3872a12b4171411b82360b7e4b9835a858327842f089e68557299453e865314a90a461ca833684170f34293955484130e542d0411b8236268a0f7d33d0779046e34e85a3023506b60bc93bd0d6a151433293d482371a7418492cd05220db41b8827d24c22f74996817927ee4dec97c904882230db41b8817d124a4982037c111138a04444ef81111576531c037869d2986170401682ab061a3e2408d850706ae06b208dc69d061a1a642c48fc107aa544c105811a82234a54088806f0c3d044603785c10d3a04441d7852d24564dc496e8127024a0c34334866d0ce23f442d7903d03de0824714939528e202c44b442099b9215da0f7c01d275e50140f74111a52a01bc14e92330222141c03785c1005a1a7400e82090d360c349d7835503dd08264d581f1132e225ca6989ae83df0d4cad14111a46601bc2e086770d3a0ea41d385fd022216bc33786670b1a082418682df058254c4a6c813d03dd04461d383a900de1a7491985c107664b547b291a71eca199c2fe8677061a0b7c104873b2a6204f40884209841213621d3c3a7075301bc2e0802d0cee4d2c1d4409f81ca027a1d4c2bd287a1a943f590050fda1f24555926f0751127e2fd857c874f01bc14e43a586522d0a16fc30d13b10b0626c869b13b254c40d381efa9c20446878825a80df17040378589298e2aec34c83af1eca044405381ef03f61dec08dd2d5074a19dc885811b204507be1d283af0d32162433b92d52216046c81183a7132a082c17f41118d32530c160406f85be563c16f83af275604442e0802d03de0d3c1a483510982127c03744c1a59a14b4ad141ef85be0ebc088836f257e07bc2d6449f8a1e526a0f7c66d03de130a16fd2950b820b7c1a4835a87634b34432916485bf0dbc2e0802d05be0ec4146869d12e6127c42289d11355127e64d869f0fe61b343f6878b0742287424f863b14122c5c30683331611127e3cd849f12c24eb4556449f8f362be21d8c5f51e4241d4a60849f0c7e19bc33392b705fe4f940c442df86de0a342e0802d143e0b7c03783b1135213044da9292943f1a6c2fa8f2120ea530424f863f0cde4adc17f8189027e4ed2037c0a700dd28762ef863b09352766336957a936b177c3068605136927465cc958d107d0d5ea6783571576477c80f406f8742490c03749cf939e27fa3bdc2bf2ab11cee9928f652a1e5384a98464b8ac2541422a864a80df029c03780548e631cec1958730830f2edc4188bba80df061c1958333158e01bc56589d91585061e4ff89cb13a227640c345c18cee4d2c919802d003628742358b9b0b821dea50ec9ff140a17045004a0993fe20c41d0450f8656143a4efc3af298d274654f832d1665273e5b6883116e1142e184850a93972ce455245c18d3a181c18485c0938b17f47e249bb834a036a485c2411c91145628a890a84134af4104936086af0d5c39949b58a3227324cac02711a2372406b83ff0a8110ae873842a8b27439c1f6402f805e00c42c941c5a29e43140e249938a6a2f424c8c24b06dd263e4a6845d127d262e5fe8bf10a122fe24c2c2811d5525f69d2836e841b17e41064979944228947dd8a1e8fbb284422e8a0a8a1f143c3ee4977917e485a4bac29b2b4525b64b68c4e92df326463d450f8a36143c4c2496d8a1231324b5cc77072a313a213cbc9139204cc64b40ad815a109a4b4d4030309259e4da955c8437086c65e4957918a15245ed487d90fa036a422c1f1139d20f6422883d1c011f463e891ce8437300c10d8b0492a74ba4252853e8bbf177c63f8c7c8c570314063862a8bbf322c9e08c86835b225c0d689968b8b330c2e285df0bc232e2485c51913890b0e30282c292033cfc4e848dd82fa20a48b648999c4a3c1c0a98ec0908b39bc0ac81531ccd20f6a998e0c90530ff406d481184fa0ab2407cf4f02ae3a9a404c8090b6e16e47d848099e9216d47aa47579e2a38c40a98ee08e8f038484d46c79e3238fc11e8f3c8d030a6488d9116848f091ca6445fb888e15da2e3d17f04b116ee506813314ad05ee746817b0af514867d88f550b723f1a285c37106da498413e8c64879f176c2c0941685bf149c16f406b892e01ac1be8542877749e44ef8bb2876319fc33e883c866f202440742ef88ba416c9cd920f0c7a2314135819321390b461958bd6841b46ac8008fe701b500669068b9f240a09c400c41d99882143c61f419b85de) (ReplayFast.packedGroup 6 0xf4a2c88390daa1b847a080c51246026c79e82352421212636a86e103a63d1c07d8e1b01ee38fc01e80dd108f027420388438a763d2a41cc6d50dc220e47a041d381fa3d0413580fb1c36019c07b8e3f007a022477d80dd1afe0f4c7a4843f07be3d3ca2c86d30daa20ec3b886e11e8a064c0c6818f1ea23b9475381d3107345c478c41d3822602fc8db88d10d360bb40e98e0e904b019473a481f920e39d240ecefb1c36551c0ac90951ce9201e69386b48ffb05648e2467b8656280217ed10b05f918865418a7314d219ec3d590050c4119ee5418a7314d219ec3fe86218c422a023feca8514d229cc40187ef266119ee5418a7314d2151c33d8a4b241e14444a347f99306103c58347f58a8e43e4a1b47d780a21f0643b86b48f7f0ddc203934f26be02723dec4472b391ec633f936520b9005e21f85bd270a4c6c00b800722520efa3d0d0210055118e31884628f37434422a85788ef707cc5748d768e9706ac806473b83c201ba396c02d17311bce568853e8d730a3c480459192da311a173d40f26ae162ca0883e885b70a2417394a905b61642341c06d011e10dc377465584ce4d6a1bfc10b06fe417a329c189030a0434467463f89d2051a14ed297053918b61978a3e853b518433c859503e601bc42d829c892746b4249461f82aa055c70a460b8a12151c24588068aab15542bb41d389de13dc0e94609904a243a2ffd1851dbd17ee07195568bdb10bc20187f88b831bf43b284d3087a501c9b745bf8086445c6a380e71df905260a38149003e030c80f42b181aa0ac2012cdfd114616fc012815b1c0516fe4518df71bf116be286851114b10ac606182b08b5b036489d45a5942204cc53345a39e9210f47a8458d801e402a2c4c5450fad0ea61d48e128ac3232490d455b8c1a32fa24cc69909311456613924d1875143e4f381e51401142e49f8395128112b6256893485e7137c17944db8a46136a1a8c35106d9136e74d808289b31cb4a1b44c1970e2dec5b744b398c20e5464644ad83ca24da0ecc85103b11266a17810b29b1124e15e83ba89234f644ff4479844e52ca213c0d501ae18b21aec7c110020d72041c0831129103e0c3801a8767498c19982c0875302bc93283a783ee06121cbc1d300710b1e87b8b00851f1454a5a4187805a061a141c41d0d6907de08693b4830f061c0fb869d061236e480841f783ee268a122c1ab041b068c29f41f7830e07dc056cb8f015e06140d285ff259a479429d92ed06de0a0c05641f783ee1a74442850a83ef061c23c942903ee02bc90b802b242907de34e8885061251720c3c06f03c2109c2838397030e07dc10686510d421fb432c828f2a51083680a867d0d0609145e341f78d3a51220c3c397084e0ecc0c3840f00de07840fb8583058d07de9b483a6830f0e5c213859500de11c40f083b3093207dc0e785070aee15f422392cd06560ea4106818709021a0ca4790150b062fa21d4c3a9202a160c643941519050ea633e83a8872f0e5c0374471806e4f32163c4c1058d109e213859500de07841d886a50fda196408e818904ae473434e806f0b2a0ec4184950b04a20dc2213c06f03c24c0480989fe881f1a74a84899a8033569400c43f5a21a4de40c143b38d3a53ac2ca83b183e601ba122d015048a1a0c28d8980874f405412286831039061e0c38bb8872f078498085a487230e54259435da7be132c2df4359958e272a1a4c03111b90bbe288881e85c703bca4c42ab86ee0fd2151c687266508862a28f10835b490435a411b81ea1e82037c02d0546046c11a81ad044201bc52a944706c24f8c437886b14fa2a4c54b82ab0a362542155c45d0d4a4e643f987f50d9a1ec4177905b241e4e6c30586090326275a037c221035a0aac03742c7995e194c6434221835a0a8c08d82210692511a110c1ad0546511c966806f035a046c52a8a6515263c8c3de87912a720b8c53885070aee156c1d3420d872a0a449e885a10fda141c3df86a10afa1d2432a84590596103c08e890880df0a8c0d6806f180a046c1518221058e083412a835782f20612163cbdd04431a7423841ad8546046c11a836100de06b42568221058e0d5c4b183b121ba1fcc36694bd21b10d5e1958a24858f43fc16390dd0fe61b341958356858f0cac5f34221895a06b4151811b046a0d84037835904420ec418790dd0fe61b343f687c90f6e19f411a835d0b064a6c96b838f07220ecc1cb894d14f2218c163851b27561f8c5368547092640ec201801886bb43743fa87b1152229dca6a93b90a8a1db490782d58a0e4892110d0dd0fd640141b0822118a60b546284221a1ba1fd43d887eb200a136411082d5a7fa520a110c30f21ba1fd43d887eb0f2a1d2c802867d194e247c48e89c90442146c98f8c130d72255c2b7903b04ee32dc3fe81af15ee1bcc3b78753068a0b3415b835d192e109c82182d509b61244a3b44d9997632944e3851b27fa483a260d0dd0fe61b343f6829114b2130486e87ed0522297a260d4bd14c108862a29299044112b60d682a3023612b41a4832b145620c451643498d3a0d242d144ad835a43743f682a3023608d41b084ad09820a441d844c194be20c453044ad86b206b4151806f065630044188bfe890b4b3496d887c88e30dbca7b8370841b1ad412f8665064e0c840bf836719f6359a0d6c11b252e)) (q (ReplayFast.packedGroup 6 0x16cc01685e48007031c0008f5307aa3d1c270802b1e9a037420480031e8203e470d8011033a3d5405088c91e96140c459419d886a118a050cf4700563d34204800101ba35fc8e785371e9610bc230856308ed004677d87830f021b5c37081f5103d000e00083d51e8e00ac7a684091afe3d4c270863707ba386c001813b086a3d2c7aa88c90a6e473a000c02b1e9a3d4400085691df5000e0158f4d01ba3d4c5808637250d00067a880011e92000c71f8efb011201b40158f4d086603740c9801105c61bbc1798e1b01f2027c7a04011802200ac7a684330aa6386c07c8f4104ca3cf40ce87810ee61b840508f4b06f210141f940a180563d3406e80c5063a45bc78c9211046a028218ec40108120c722a9c01100563d3421980dd05e61e0c2308401080a10247a5831d9e8e0df48e942f3807a01dc0158f4d01861da436b88fb28b2551c0ac8f4f1cea042c03284c72ae202dea688f4680233d540088f4101f2386c77d806d00563d3406180b7063a1cac3c1877f0dae0bcc3cf88fb0c36154caa38159098e209218ec0111e823bec0c980f91c3600ac7a684330c1e184c17987a30aa10bce06187690dae3b3c93d88fb098e3a9c0ac8824816f3bec7aa808900563d3417186311ea50046044806d00563d34135863505c63bea001c0011e9201b47a8802b1e9a03d47a08efb00063d2c04780111eaa09ac31a82e280233d447a5808f1df603d47a0806d00563d340088f3d04ca0b8c04fc6371ea500467a580f31c3600ac7a680c50022027c1269210813f386c6af8f18802300ac7a6843301ba031c06286d30dba1d943c3913508ca16cc3178626800703d47a0802b1e9a10cc06e80030da61b743b28787002211844af83730802474c7aa400381ea3d040158f4d0866000c04f401180563d3407a8f4112be3d5421980dd08ca18bc0798e1b0faa16cc31540039df603cc70d806d00563d3421980dd0f061dfc3b480b7102a000c80380112a8e3b941de81dd898e234205bc0f51e8203cc70d802b1e9a031c13582651eaa3cf405b83ff006e0dcc57987d50b664aea05bc0f31c3600ac1798f4c800300ac7a68f51086600040ee8f4b070602dc71f80f301ea386c7a0826b033a3d543c191d30dae0bce20c95191e8d02de7a8802b1e9a10cc05b86e30dd21b5c3c3819d1e8203e477d8e1b11f607d40ac8e74816f3d4400081dd1e960e0c05f80b71c3603e47a08efb04d609947aa8f3d23a610048b789071e3239d473281cf0ffd02de05b80dd1df60bcc73a8159061f3fc447d42f380563d3421980dd1df607d436c86dd0e321e1c23084091e8e0f540e38f4e83eb3bec01e807701860bcc47d41dd80563d3421980c303ba1e0c3c086d70ee61b840fa8f4101ea03e471f8efb1c361014483803d11f639d4179d4592a8e3d3c274806483eb00ac7a6826904ca3d140fa8e3f121e3d1c580824387ae386a0facf3d00563d340798e1b1abe3c64126903083bb00ac7a680dd08c2101471f80f5013e3d02000c02b1e9a3d4421980011c7e03cc07a8f41033a386c0338efb00563d3421980dd0efe000c803815f2a8e3b944828f4e8007019c3c1877f0dae20540019116833b00ac04f8f4c800300ac7a68f510866037404480011d4e01a40ce87710dea1dfc3d4846108123d1c2a784cd02930f547a7400180023bea04fcd0f1ea50006044802b1e9a3d4421980c503ba131c0fa881500ce000470d80f91e8205247a5809f046a090411c8f1924223cf20a4c0671c3600ac46483dd0af605247a986af001e244a0fac02b1e9a0374369877f08c210247a383d51e9e0f5c70d803d27f507767a88193011200ac7a6843301ba167c01580671c360f742bd885483a701a4753402b81ba03dc07d8e3f1c3600f40ee911703a63d5407b8efb03ea064c0c88f5100563d120fac6d90e321b5437086d30e16077407d8e1b1df603dc71f80fd1e82037406281f51cea49c477481b312463c6411a83651e7a4a840e78f45061e0c740b38ee483eb090c36a86e103ba074c7aa80fb1c3603dc71f80fd1e8207d4179840110cd0bce3bb916f046a08e478c92131e7907d636a86e101f6386c07b8e3f01fa3d047a582f31e920f4c7a3840723da37fc8b782350472165478c81f51e790bce369876503a63d5447e85b32625090e0e98f551df603dc71f80fd1e8220e41218e7507b20bca121c6d50dc2090c7744839832606440c78f511e8a3a9c2728e5c85e73d2436c87190da61bf40ee81d31eaa03ec70d80671df603dc71f80fd1e82037406182f3086e168c7a58839098e1394753884992ba14ec77248399cba455c7a242f38da61d94044883b1e8a0bcc2638e5d1ea217042fdc0651d4d0bce1de919f056a0dcc7a38f4b0822474a0eec0fb1c36019c07b8e3f007a022477d80fd1e82030c05f8d7f02be551c0ac881d1e9e39d4032810b098e13a42728f490b463d440c994cb0da61b5c3b2883b0bf6467c1de8f451e7a3d1c1b982f303ba018401c41d381f6386c07b8e3f007a3bec06e88391e9e074c7a88849222e2146aa3815909ca141473a484990a23d2421f81d31ea203f47a0826b01f6386c03380f71c7e022477d80dd0da621243b8818d1dc9214641c83d91e9d074e0e98f4701fa3d0407d8e1b00ce03dc71f8efb0882064c8ed86d723e120e606e80fd01f603dc71f8efb1c36) (ReplayFast.packedGroup 6 0x11c71f800101ba030c04081b50f9e0d947a080f91c36551c0e38115028a3d3c27485531e9102060018f51032600ac7a6856908661c4c38d879f0f0e154439586b70c5e477c7aa404780563d340018f510866000406e80c301e603d470d8f411df6019c2b48193008e012c7a2836504d21f3c389879f200e153c0ee8ee4809704547d7404780563d340018f511df615a407980dd1d4e551ca0f87170dae0012001c04b000603cc0c2404587ba3d22001c04b1dca01147a3800100063bec023802b1e9a386c04085bf0086246436980791c7e1c2c07a8f4106ca3d140a5805782d2041c753404b808a3d1c00080031df6011c337866b0ce200ac7a680dd018a35fc0258e1b0102019c2df89190dae38fc07a80a51e820c7c29d8f3d1e9610bcaab404b808a3d1c00080031df6011c337866b00563d3406e80c31afe03e40798f411c7e0124204900300961b9437386e90e321d043c387fb1eaa1e847a2836504d206dc14b845b004e074c8124045813e386c0f78119013e386c0798e3f0002000c77d804700563d3446f871b0f0e015c022837b06fa3d247a584050fc9015e0158f4d02323bec0008003008e237c38a86e10ad6027c70d80f31c7e03e47a080dd23ba027402b840506fa3d2a023c191031e3d140a58ea6808b03cc71f80010cd619c405f8d7f008e011478c8e75021e528a08ccefb00060004337866b018635fc0aa80271d4d027e77d802b1e9a01dc04081d11d4e063c08c8f4f0ad6027c00242f39cea06ce2c28ee482333bec0e88ea7031e01dc0408067000200ac7a680dd07aa3d2421881b301ea3d0418d86d72aae3cf40ed82f3011e022c7a58ee50232391a179c00100ee3bec1ea8f49036603d47a0806703a23a9c0c7802b1e9a10c406e808106361b5caab8f3d05e60c647a2431b80ee0012179c0771df60f547a481b301ea3d040158f4d08620204033883b0da600120e8c003000204546e4408180060004337866b018635fc013954680af000406280bf046a090411c8f191e7a074403190490455012e000866f0cd619c40628d7f046a08e402b400380563d3426380031e8e012c0408e1b1a8e1b4c3b286fd0eb655c47a484f51d4e257477281f58a76243c7a540818096000c7a3802b1e9a037407980811c7e3bec7a484e109ea3d3c753856b03ea1b9438c941e83eb00ac8018f4c8097012c77d80811e92138427a8f4f02aa3a9a040c0031e8e03cc71f804900563d3420484c72ae21d9c37082f28097131c0018f4700563d3470d804b1e92010c1ba8d3e8097138427a880e8007131c0158f4d000610c42178f491e960f5427a8ea707ae386c407804b1df5015e18f8f3c8097001436986fd109100168918e1a800700ac7a680031e9e0f8c70d80091df5000e02b80051c36000c0af8efa800b141c000866b0ce200141eb8500800b0004335867105da045427a90668007015c0008e1b00060204753400380563d3477d818f26b23bec0c784c7000200ac7a680dd00961f844ae82cd000a3b9418d8361000502061768115236d015e77d8f4503ea386c07c805706d202040f7c3e31e9d02060fa8e1b01f23d041b282690322020471f8089098e00040158f4d018602fc2b5831d02b6055473a8ea709ea42547a4910b00da0dcc0f7431d8112205c3a341f58322020471f802b1e9a00f40048f4f0ad606e6a2c809f8db21c64881408180563d3407980f51c363d0477d8365032200240408f4e801313840fa8f48800715ac0af913f28b100060158f4d00020c7471f83ef1e8e06e40018d7f086a10c42178f551e923d2c27684f308324c22001c31d1c7e000c7a780091c363bec0af802b1e9a15ac07a8f4106fe027ca79437f8372131c1f78f471df6002470d800100563d3405f8d7f000a00fc0208e751e3211dc7a488e91d4e13dc277837e88ef06e42638efb0012386c0018f4f0002037427a8ea7031e4b120dcc0031e9e002470d8efb02be448c0158f4d063a38fc0018f4f0012386c77d815f0ad603d47a0800101ba1b6438c847703723d1223bc0c70afa54da1f7c003001200ac1c783ee863b0c7477d4467885e3d2a231cd7f0d690c760048e1b007a000c7a7800100563d342b5945902be1b5436c86e10e3255bc772831d080a210a004c0f31c7e00ac7a680091e8e10240018f4f1df615ac07c8f4101ba400c3748787013e119a004c00902770f5c7a4400981e638fc0018f4f000200ac7a6813b1e8e002420084050eda3d2a004c02b1e9a10c477d80f31c7e000c7a780c30fca1e0c3c087690dc2241c73a82f300120ef426384cf0bf50bce079831d1c7d04ee77d80f31c7e00ac7a680dd081201243f287810dc20272001c02b1e9a03740018f49027638fc17980f91e82118c7a3840900923d4c31b95450f021b8418e446387c60bce09d80031e92000477d81b39c7e386c01e82f301421b8c387871703650fce4218ee4836700ac7a680dd063a10147a5853b1dca06340d9832902d50c7606e809c8277000407980f51c363d04050957300563d3400080031e9203cc70d8efb03ea03d47a0843101ba031c36d86dd0e821e1c09d84650ac61fdca9b8f4483eb131c27288e91d4d04ee07a8f410056027c7a640a19df6214470d4003800200ac7a683d509c23d1c7a980031c7e03cc07a8e1b1e8247c431b86db02761e947a588c90023))) (q (q (ReplayFast.packedGroup 6 0x2405f87cd0192141c1f58445026e38fc0a4c0590842118a09bc001017e1f340648e1b1e8e3d2c00181c8820f098c06d40bf9d4e3d2c05f81071e9d02fe004800307ca0f6470d8f49017e00241ec8f49086e0f9470d8f53011e03247a384c709a63d4477d8119888e010c7a492cd00d2000c00080e7031e240c85d91eb0da6202438587711cba098c7a280db067206940b68ee4820f041c263850700e21ac44cf41079d4e3d2c0648f470012000c08383db1e920ad43b3876b0dc240a44ae8ee502fe3bec71f804901c24d9a083cea71e96386c0648f470086000c0e48e3f02fe3bec772909128b10326004800307be0f841e98f4f1c363d240838ea7099e23cc7a580bf817e0ad471f876b205205fc064410780e24f92004cf4d020e00240b58f4e820f00247a986b1005a29ea05bc3d70f9a3d247a98ea7099e10c47fd818f04c60054389877f218e340c68783610c5e4e247a040158eca1bf41de8015026d01ce077800311f61b5436c86e10e324a34ab783f280af386c0018db080133d340008119000601cc7a38d470db21c64369870b1df603bc48c8e3f02fe3b940c681b50ad23d44004850500ad01ce77d807300963a9a039c3e31c3603bc0019285031e01c4388892f03ee3b92038cf5300e63d3c05b8f4d000648941d78071020e0f5c0a4816502d715ac77d4165937a270c2f0829d1381052635789670ac1041e7a980731e9e000c7a481070d6200b44dc41078996133c7a885051d4d01c603986ad016e48941d78f531e9e3d3400180710e663bec2b589bd137e17744e1407180e601c49124073816e3d342538001097612e47a38523020e10040398119a232386a039c0031afe03ac0218d470daa1b743a1878700e60e641cf8f4906e60ddc7a58f53012e23240ce85991eaa3c648cc85c920bd041e08384bb1e8e02dc7a680030002148c4ce89b10812117471f89b700b202c4734898d065e25c2083c4bb1e8e02dc7a684a7000604647a483750292059470d8043020e351a0b2c0012231052625d8f470002102471f80591df605fc7728149203e386a0a4c18d01de131c00180431a8e01e436986d90e161c640da85691ea21414753832902d9046629884bb1e8e3d4c08c8403281e3d2a08cc003005a2682083d3450da902de08380b72449043e1ed8e1a816f02dc25c8523021e486a05bc0b7282204647a783e51c36000c25381071e8e02dc00084431ea60f647a4837511623c6402f848705ce465a08cc2d5020f23cc083410fab7e5412083c0b700020f4c7a48f4b06f23d4c25d8f4f094e000c0168107090e111c2248f511eaa132c939884d0a3d041e6bf93351ea61ac42e9880901e700b454640c992ba3b9205bc0b7244a10748e640bfa37623ea05bc401094e12ec7a383e51c363bec073804300060f6488b8f490daa1d0c039400380063bea050c2412b3e3c62038c00129bd012e08594d0804f0394a27809c800700040018e1b004e3a9c0a691191ce900ae000901e804f000c70d8001004e39d40ad802b1e9d011e000802ba36a0f8c7a391111ea20f941ee8f4d0b4603bc2b4809f212e38fa013c0031c3600043e6400380ee05640af95471cea3d3c08580a11ea2000c01384e90c7e051424c80d7230e23247a38f4b07b255b47a64027800601dc0af8f4f0142056473a95470056009c0d380d51ea2064c08580e7008e051c70f9490808f3d1477285a300ce35fc26384df09d6012c95a8232804f00ac03b815f1e9e02840ac8e752a8e042c0a280271c7e148ca4040279dca168c7a48f510326039c01e810b028a131c0458067000253447a3919f0f7e1d9c3b480271e9500ae03b815f1e9e02842d18f510326056473a954701ce05fc71f88d1098e3d24085803d00563d2ca688f47056a101c99c402b8112234426381a10216019c00094d11e8e467c3b38769004f1b84377900304c642cc7a6400380ee057c7a780a11ea2064c0ac8e752a8e042c0738067000235fc338866b0cde000c71f8089007a02dc16682ed057a0afc7a294d11e8e01c47a485a3004e00ac7728093034223448f183492166131c05f905f1e9a1b1c895402b9ea2064c073802a804f035413180270dde131c3b4919e805705947a2803d1ea2019c02380bf1e7a4d0c01540bf811208ac57982351eaa026c13b872280e3042c6bf84e9028a23440648ee50f7e3d2c1c188c920be174478c8af300e23cf205bc0031c7e01dc0af8f4f01423d440c981591cea551c08580e7103a43ec43f88c10c7e03542638f490b46011e05b8f45007a02240338001233e1d9c3b486e10dde026c1348277046a3d047aa86f70559000e03b815f1e9e02847a8819302b239d4aa3810b01ce019c00181a703423b9402388c10c7e168c7a484c701163d1406a80590122012c0ed803906e60ef43b486ef04d23d04040c2490459012e7a48f3d214643ac00a9302808f068402c82bf12a500ae18b808b02d6065c388854a80070164048866f0cd60284aa38d7f103a009c17682bd057e0bf426384e91e8a05fc1b98f490b463b9404583bd0ed243ac3778f3d04ee2bcc7aa40019df6011c71f802b1e9a000c7a88433000203740618569032602047a2804b1d4e027c7a380bf0a9e1ea438d81b52a8e05540f740bf80063d4426984cd02923d2204fc40929d2400a040c0031ea2064c0158f4d0ad2) (ReplayFast.packedGroup 6 0xf547a3804d06ee0f647a680ef085e100c1ee8e1b1ea6351c9aa86d30dba1664385875b0f0e3c640fa91af1dca3d041238105031a059c46c88d5043a3cf2004c07b021e0022005d02b2a5d002600480050a76060a004cefb00123d3407780031ea2064c2b481b5001a3d1c00580030e2e1b5c6a38e1b008a1c4c001800d1e8e1c5c36b8d471c363d4477d800b0b82011e0238ea680133bec00583d900110036006807b82da38fa006c37d0016001473a800300f6106402e800d1c3600fc1ef8f4d01d6445c36a908b017e0ee425381230206041475388d11dc902fe0008419256e543c72380bf089a05da05fc419290900361f1800b817e002c00680c987ae3d1a005c1071ea23d3c7a484cb0b4602fc0028e7500163b94082800301923d1c1f08f4d0aca066205fc1071ea2002c772816d1c7e3d3c1f880011afe386c05f81c901d23d347a08443082a50647a480e50c8a43f2083c10702da38fc087c41b08c5041e3b68f47001b3bec0028e751e9e002c77281050006462437c81688017043c0db8f4d02da38fc7a783f1000a39d400185651df6064c0d980ef036a1c5c389871b0e021e1c0a88ea70342002c7a384190e56066c1ff400b81de15940018193036a1c6c3c387170df21c4c04b83f1000a39d400090b10e56002c006819b020e20520e4ce1b01d602fa0dbc16d1c7e14ec7a8841508863d3c77d83ff0367159c0028e7500060dcc1be83831e8e3d2425584cb0a3902fe05f8f4a83371e7c3b284330aca3d2c225844f1e923d542658ecf0c1a153205fc19b1c363d3c7a680051cea000c01f91170da61bf40a88ea703461b743c3856508660fb405f8f528347001473a81a103663bea0cdc0051cea386c01f80030346445c369876511e63d3c0cd8f46834735fc55b419b89a2503c7a4419787a63d220b6c005121101ee0b683d500f505b600292290002106495b805d06fa0ee42fe846280f73d2402e841900024adc1be84c707c60f7c2918e1b1e9a0ee4a878e47020201ec75384e502ed01ee001807b205225749b7810f1dc9002600483e51c3500260b68f4901ce065c36986d90eca1c64221800300020f7c7a3819b090e3d4c1528f550c8620e40b58f41216604dc004419b8006158c2b981b503263d420cbc0e7000a39d401f81958006445a0b6c3e51c3600141794169800a39d4082818d02d105ae001827f05163d0409b8f4482d31c3c0b4416587b63d2209bc0ed22ad03960028e75020a10f42658198819313445ca9188817f4b3400084651a1e18c47a0915d1ea9028600181a9017e3a9a038cd47225a17b2015c04328b100260d18f44800b00242b1800300e238fc02c817f1df63b940c680051e8e02847a680ef036a1c5c36b8d470056386a050c00908e600147a380711c7e3bec0bf8ee5031a016400480011afe02c43e082350ac6000c6bf8f4101da06d438b871f0bfe1ad478c824f009e3cf47a981bf231900160388e3f1df605fc772818d0012001405080b787c2386a050c5630006039c0da87170dae028488f8f188143107c6bf85fe800b01c471f8efb02fe3b940c680090ac6000c7a680ef036a1c5c36b80051e9a02847a484311df600242b1800301de00041f180e51e9d028612180711c7e3bec0bf8ee5031a00242b180031e9a03bc0da87170dae00046bf911f1e32108c35a407388021064233846080e300242b180a11c363bec0388f4d01be000c47d80730db23d4438c958880e302dc7728efb0142386c0388f47001203241ef8f4e8193024c06f85630006000447d86d50db21b8438c81b5038e06447a88f45088e49645928f3d12463d0205bc0992801028677d80c91e9a00240388f47014200041f18f4f0ac6000c05b40e5802a1f347534015831e507c26780150e25032603883e11e8d0286072809f87c23d32038c07101c23bea038c0090ac601c47a780c91d4e02841f283dd1e9a3d24218809e8143158c0018e1b1df60284a0f40c980e23d3c00485630006000408591111ea21f3470d8efb03260c3a050c7170dae23ea038c00100e23a9c05080c91dca00242b1800311f61b6438c956f1df502860388ea700023bec05084071e961f3470d86eb021f14ec7a840a18092000c00080a101931f3470d40718a0e01240048563000601c426784cd1e923d440648efb283e1c54370884681933b9400492550092000c064809d0dbe1c2c9c7816c8193012400184091e9a0f6c70d8efb0fd20cc448140718012141c92a8049000603243b586e500e2400c04e8f491e9a101c7a5810f1dca0654889410f8a763d4477d86eb021d0326004856300061c6405fd41f1df501c61ba80490ac6000c6bf84b107820ef415a8f4d0b6602e421f8f4b1eaa3beca0f91dd0e2a08d437082af013a3d04200823918163cf2004cd7f001202fc55b8070814323ec06f91b880e33bec7a98009017e110c0008487026e38fc0648f47000605947a4837500e23d3c1f28e1b11f61fa436982350eca49cc7aa864301423d02038c0c91e8e002405f8001026e05947a480030a0e0fac35887cd1d4e133c0c7807109fa14ec8898ee480e301c44cf416587b20f6c7a78e1b0dd6256c7a841498336130209bc009017e110c0a440bf81923d1c00080bf0f9a386c0218f4b000604dc71f88fb01be101c8dc4137817e04dc7a7810b222205fc2a041378002)) (q (ReplayFast.packedGroup 6 0x34c7a74015808a3d24000800b1e9a15a40c980051cea0f541eb8f4f002a386a022c00100163d340c980091e96000c1bc80471e8e01147a784cb2b221dac38c88de808f00247a58379001600047a6856901de10e4001840300e2118470d8783008e1da4ac840458002002c7a6856901de064c00183e300ae1c5c0da40018016064c0048f4b000a39d400180451e8e0134000805107ca0f6470d8f4901ce445c36b868280a33d3c0048f4b011e01147a3800b0872064c00080731c36001473a84ab06ee000c1ed93751e91000600580810002014470d40478016132c26980471e9d01461ed83e51e92132c7a740018166098c0028e75008a3d1c02680091e96002c21c800300a2445c36980011e9247ac2e08ea700f6068c7a98f41259a43444044001800a39d400083d9088a3d3c0a892cd1d4e068c06d40818166020470d80051cea01147a3804d00123d2c00584390006445c36986d90eca1d7c8cf8f4907b23d3c2b39280810300247a580451e8e0ddc00580051cea000c1ed83e51e920d1c7a7407b800209a4132826b1e8a3cf47aa80952239014681486d90166001473a80451e8e01340ca4045808a3b940498051034202dc0048f4b001610e40028e7500060004033803f01ce445c36987650eb64ab413180db089211147aa8f4906f223f430b83f680a3002c0028e7500063a9c1f08e1b007e039c88b86d30b82065a022c0051cea161405b4015807e06e2005c0091e96005421b842f1e923d3400583d31e8d002e7a8800b00123d2c00a843b1eaa3d3c0028e75008a386c01f94590db21c6436a8743017210b400084ab06ee0e642038e3f0b0a024477281a502d6036a022c0091e96005421b8f49085e02c200ac0511eaa01147a2819100163d3c7a880091e96023c0028e750002005470d803f01ce516404f86d904d24d0c38c8f41104e05b405081a51c7e15ac77282491e9a04d48988f46802b01447aa80451e8a002c7a78f5100123d2c0028e75000202fc040807b04d24d0c7a088270f32069478c8ee5020a00541f08f531e8e16641bb90b1073a1d8c37d4015800a39d47a880511eaa00040228f45017e020403d9343104e0694772810503523a9c0c8800b1e9e000c7a6856b211a005409d8f468103002c7a780091e96001473a806d1e9203247a683d71e8e12ac2018080819301b40b240bf9afe03bc07080ed1e9a38fc3eb8f4080f701147a2800b1e9e06440048f4b011e1dc4389816d1c7e1bbc3b08003026e237c7a08f4d07c23d4c03d8f46813f019c04f4051808a3d1413b819100163d3c0048f4b011e001473a80511c36019c01f80e7013f41e4a2c405180a23d1c0228f4504ee002c7a783d71e9201b404f819100123d2c047800301de15ac84f4051808a3d1413b819100163d3c0048f4b011e001473a84ab00e6386c028806d1e92020420180b187b63d32040c0091e960ddc0028e75009a1dd2028c0091e96023c0058f4f008a3d140c8827700e6386c02880ef01c203b47a68e3f1e823d4c03d875d0eca0a940b2407b80123d2c1bb80051cea12ac026839d0732166420082b31e3101460048f4b011e064413b80731c360ddc0028e750956013400186ef0dda480c37c876121861c4c1cc8401080e38fc0288eff046a04dc8c48f4100264a9c9ae8f3c80e7019c0739079005501160058f4f1ea200247a580051cea00040d58045088e403479e80731e8e0134255837700f6386c01586d30daa1d6c3a18399080e38fc0488ffd0fe23d5203dc0051cea002c7a780731e8e12ac7a880091e96000c000807b1eaa40847fe8e3f0126101c40d81051dc901ee00280731ea206ac0008045088e403403d91cb164901ee7a08f3d04e200247a585eb1e8e3d4c3198165054a16d430e4073808a02dc0028e75007e3d44022800b1e9e516403d86d521161b4c39780051cea00fc0d58001088e403479e80091e96000c04891311ffa1ef411a8f551126098c9ae8223002642d2022c00b1e9e3d440048f4b000a39d400180011e9a05b4077856b1c7e02447fe8f55008a386c01f807128b253cc7a386d30dba18d402e872f0f0e3d0403980b1254e0acc11a8f3d1e3206fc9ae404580163d3c7a680011ea205b471f80911ffa3d5407780451e9200247a583791ea618c493987690f06340a022c00101223ff47aa81ab00123d2c22880db201a09f479e8f410c6a0aac064400b80163d42006c7f710761ce2005c00d1e9200247a580051cea020402284c709ca0ad40058ea6810300247a5800d1e920de421b806d000a39d4001800107be0f8c7a68e1b1ea603bc01f9117259a015c369870f0eca0efc4048ffd1e8a06448758f3d104e06940d48ee51d4e059c1948902808b00247a5800d1e9210dc036808f000600047a38045088e0f9470d8f5301ce47ac85d92cd10121b4c41c877104c6036c0d481191d4d01160068f4700123d2c7a6840301de3d247a980451dca069404086092a89020696680010c6e18c47a095a11ea9011696680091e963d3420180ef000a39d40268379086e01b40478003000204140b68e3f017e46bc0ce80451e823d5478c827f1ffa0e6c7a2875d21461afc79e81bb010102fe0c68105009a1e0c3c286f90e3204841979082808b00247a58403000255148d7819d0c5e3d047aa827f04a20ab2006c0091e96023c0028e750006) (ReplayFast.packedGroup 6 0x2b0450d42a5a9be44642628e7f072a28320cac1330256039470c8ef9223205340ca42a3a0ca27b4056818d066a0a7400c8a1b027611641998e5f13a90a7619a9065031a11741518a1a852f4d0471c428383ea27b212ec6752082404412e41fb83f654041b7425d86b6212c2bf4249823a355ca78419583e6398c739813301c90636a16818d032a41045344195a85a06344fb8675109609220c6d42d13ee06345348333252a27720c6d42d149227dc0c68a5720ca283c33a825d066627740ca91f914d909768b98a6a832b0e542ed819514e10636a1689f70cea1ad40c682498656288a123c33313b9090e71986570721075e10b81d72a9508ae6378104845355944be4225a7ee0e9c8bc4223818a031c24182a728a1088644d80a6843b23248e1853c83ef4e8c94541f5866627520f8c621150d0656199884f10a6065209dc511054501ae035869d133e26bc0fa8507005a04ec8ad8844827743743f590050fe61b3434e899f0a0e181ca4186390a8a11642ba406b8a0e48941d781f703e201ac0bc8bf70a2604ea0fbc507244a0e8c91d81f100d604341c78061092e4b4433c81f5005a103c97e910b07761eec3f9907283eb07c428389ab244a0ebc0fb81f5139a144c64f41f7992a144c4e341f5a4764894035810d07460e3c030849725a219e4016840f21ba442c1dd87ed0f6e05e44ff832b2142301a0f8c507248a1a7428392e3133d07be444818311a232c4296857d07c200920f6ce091d560f5c2dc8ecc83cb1eb43d7878b0e0e494c2dd816083bb513435441db96321b6a05fc179017d074e4ff802d25ad074643f92488393142426c41b9801e1a820c6c179031902b64a58937065e24f4195893b066624d4056894503a24d3449c82b70392251c33a884b127e160c0dc89410a1641444a1848b0d1e142497041b98392251c94b9175037225220e8c1c9128e253c09bc973081d02b649b832b12760ccc49a832f127a07244a380ad026e253c207952500dd04de0e4894708f614ccacb9305129224e400c80090d1a176c09b8950839324dc1999295126906e600c85db08021604298894b037225144a88497244a22e41c794850b36486c3da854528e506e600c8401131e181494787da831b063491241118f222e0a00cc1d114022a5c0e98a8300322a5408882cd065e061c5204111950606e408e8a01142e0bac0cd87ed065e196439d8a408033280400c81c9142d006600c8a61092e2a5c0e98a831402074419989e70cf628b41978a410032298454885830d120b34a6a922702f2229c1f8844d281e1514568809f0c524bec01b820f2812451a00cca01152e07440e981b9023a04441998689056e2a0c33d8a2d14a229e44318395129a145c25a878f0f261e443e3874927fe079c54885830cba1224246848f0031074e500929508d507464b18a01022254d4820867515062a54197840f12e629020e4d34d185106e69968962836f178431c410f822a043a0dac68705dd06cea8f842a82f70a2c0bd411185ea06cc50081110a5a29820d9c1b3152a15546518a6d24aa15f4500811114c219e44a683090a26003c34f87ed0f6e06d41c7828300de078435a85a10b4e2a0a0daca010222489453041b3836614bc5308111140106ce2be8a0102222984575923f0cd2049c25e8963090205e445b411183662a540da8a6d0a5241940888a16836b06cc54a8a91091619d419989e7269a4044ac58a1714a22a0c15b868f072a160c970850d129906ce25381b314da328c0f883330d46279c3f6878b252a12bc548802d27e62a0a0d9c92512c5044616688ab061204420d1c8130cb62c6a0cec0412b2619520cdc00f21b9066694a80a706b1065e24a84da80173f1c00591448013451c0048750832b24343db87d90f6a4014306936d2a9e4f7c9a487350c75063624b8543082e01aa0bac64304fe28c20b6c6070fe905ae30187f4827704ec49b4169866625620b3c33520b1059649b8333014e25520a8c73b25ad04ee1958988826f15f42bb84590b1104d630389fe824722fc1b7412196c2115c00d4119823210e42208fdc82333f6c21d8fe8821f0b740a34107859a38947268f7100a20002082c34d06dd03be34d931681d708a4a2a40a9815221d2072c9ed13aa079450940e195d2359a069c4ad128d033e35a8665064102a605485f70d6a198c60c40a981a617dc29d83f901c21ad433280291c8a0c8c193900d015211f406740e181a60fec1fc853b012e17dc019801f058a05d47228327201a4004054826124664e8a069d4350bee332a067c5f704ba0984a778227104103260bc86070da22e7c10c83f1017f033c19340b78aba4a62059c5110a8e4972058cb0b275902860d5835e813f08941a58324810327fc016929a80f703a493a804107010026004914680e701cc0f68c1480e731dc039953b17d625ec837407398e60d8400782cd11e223d463a8c7921ba1cb430387f318261634366819f04d218e421980f1017a1d54a9d834480e314d44cf8dee80af3a7c70b81531ded01468c08b00809b44640c4404786e220441b6404584423b5c7f94015a12e194a005c00110321482004c60d0c0e2a22002c0c504fe450a000c0011df5000e0168a848003002c0008f4d0ad203bc0048f4b0872001473a8003008a3d2400a8f47009a0ddc201807108c2386c3c183dd0ec2)))) (q (q (q (ReplayFast.packedGroup 6 0x6520fdc195003648cc46d819511c248343e587ef032f066c4754195832e22a40ca8197065e239a0fac415247907be86b88cc83db231c195889e83d70cbc44f41e9835641f20f2c32f1149075e19788ae83875044251853e832b065443481bf8a66001a0cac195032f19d43bc86b4832b22a40ca8927122e24c4045808f014e05e44b9809f240e22ec3448197125a47e444e86651a823914226907c832f05e4498808b011e0224046862f0c0e065c9d088ed066a02bc068832509c638ea0cbc08f011202343e29208832b0cac469411b846a029c1998107865a27ba075c34f295501168878260805f00e48248f9e8017002c33c937127561a6c24a932680174dc40ca869b092a19e4967800b005e19ca005d3ab074612546488889024a1a6c33c803920da125464893ab074622240928039259e065c29191a326e206fc0ca869b0cf2002c97886ff07920f4c1eb940f256a0c3498b94af008a43c4800811b1516041a022c8c324322a2c0228fb714ed002e0cb81bf032a1a6c5d191a32756125464883a31112049401c92cf032e4dc40df81950d3619e40a084f5256a1a6c186931700160c9c075817f04be09642fc938911964c2a005d0f111862a2c005419791124b3c9b88195226600bc29191a30d36125433c8197256a05f4453958502fe15742e3400b8c46002a0dfc5250d361d3a0cac2bf25a2065a0aac7570c3e05520c6c58b0719060608f80ac82f711e405341638512189a0b0d10106e103ee68e86b48143029c512408396c20c8a02fca992ac62ac2026c133067e2cea012d43f021e19ca003c0ad031a001c286804d0b5e10342bb857d22b611ec2a2845900322974012805f2a1618949da916914b61a14532405f8e6e5202012d065031a131c4d38024809b013425f84b709890136832818d015a001c8ba805f254a14440269119205a0eac06280c701f629cc50889f914ea514415b801902f629f2026c127009a41940c680ad000e45d428880a110be27f450a8a7501060adc2bb85450e9e19ac54783330d96278c19a8a29044e0c82050c0a1009a41940c684c7134e473409380ad000e45d402f92a50a224b341148083006e05844fc81630912132410e819482c729cc2c0811d02c650cc00c87450bf23fdc9ff41638bb60adc2c081270302058c84441959d2a057c7034181856e122420581e128da0cac4c38a2482f7176c2c0835d0f6e1f8c59690a082c70e3c25e4161a59a02840269065031a131c4d380ad000e4a942bb849f22b6151400c874f0cd605542ed89fb150e0adc365833306560cd44f08a2706de08fc8bf41559c1a057c74e40a1831a02b400392a50a2241945098a110aee15f48ad854508b200643428a1a809b0634056800722ea4a9428884c720ca04cc0ab81550b4a284c50a857d22b612040f780192232176c70a4007800e4a948b980ad031a419402689ed13fa04cc11480a11dc209247558e630b7216dc9fb8ecd1dc6114c3f340a1831a131c83289a6809b013425080a1023a4cb2050d0650d62001c8b981d7009a29740c684c7015a16ec33a874f0cd219ac05081610b6e1ad47fc89a7266e17d40bd8ee282c33aac4608e7881433b844608e8e809b06340569065000e45cc02f804d056e4a540fa405f8d161a3c50a404d823e4eb43c9874905960ccc3c8848b0b2a19740e1804d02664a544ea404d8666047c9d687930e920b2c384816102c6039c02081eb0e3a1b5403e4007809a001c093923a800f0134003805f04ba02b4832818d098e01248b98025119e016411240259aae0092026c00700be41940c684c704ba01248b980ad009a02849da80250446537a050d06522e608a4966929703e61d3c3358667010608840fd81de809b001c02f9065031a131c12e8049274e45cc0568129009a009202fc18d098e09748b992cd0066007c01a913d21ea45e4026c223203d01260a389770141001e0c684c720ca269c02f86b120ca0d8474c804d06ce3ae40768181000e3a940ca90971c12463c12787311d65001e1b090650d62017c1b38e991d7203b4003823520ee45ec7558e09231e099c12b8296800f08d475c80c5014a38e40ca8ea5276e3aac133907f0526001c024803d0e7a3b1c864820103da3b820cace391d72078485f898504b10136026818184ba18048c7404d86de0a840c090970099060602f80ad06de065475282a1030208d474c8ec31c12039c8c78255049638e4759809b04de06fc37186df0e3e1cbc0f4419585424e8c8bd8253004a473494541818076407c7048041007a3a941288e38825f094c8c740a1803e060202fd2cd04ba02b40c690650266282c09781f300be031406180c713660a8c50885770142481a02fc12f08e24e8c0f9825d20ca06340568133141627b409592cd22f600948ff805f2516073c8e6929704a600641b7829d06562844503849f291d04be0c680ad259a4194097849f03ca0654152836f05365652152d065031a02b409989ed259a2d84a8841e58afa15dc83280c501fa03dc1b780a1030904be12e9065031a02b40998a0b0256131c2d282a306de04bc07c82a101ca3862097c18d015a04cc8328a1304ba282c26385a505460dbc4f6812f259a0d840ca9217003211741528ef927360b240f2832b1cd647340938a07049652cc04142a5941602b40a690ed054a38b424384470892) (ReplayFast.packedGroup 6 0x7e204ec02311a23bc4784917702523a0204cc43901323e4c04e8e59012203dc05c911d1d0e3f348ec8f0c817308d404e8e591bc2016493f409d846a090411c8f3724263df204cc09d1b4a08d4a8e88f31a1a090404c92131ae5027621e8439032a0274a0784750c450276a078413046a54742e480d50ce202e404e40d5a81e170c2e48673022e13c423a9521028902769758e3c806b110421e80770a8a10e408c8171006a2adca07403580ee043401a82350a8a110421e8439023254740b88fe51cae3dec11c8f9101fa19141568ab7076e149c46881c2806b110421e81710a8a10b4220843d087204640a58235031e3ec47f2809d006e00d41c5822d01aa51ba04ec441087a547472b803d016a01f436a86e1085a0ffc200809c831f23cc11a951d281e0e14464841309f237ec053823082333fbc1ec8118829705b40a581719be20f646ee416d8cd21a5c34c903f0a7d052e11a903d029619b42e8414b846a489c118414387060e2c2ec410d887a11040868ed102863b8a086c077087215140868ed507b21c32086c077087a08d4086814b02ea3ad20a5c23503ad043603b8235021a0f648f38eb902963acc9c8862f032d052e11a81e4821b01dc05a80bb046a16cc2e6810d007e050c755807d0da64294856814b050a3aca0a5d0ad0402382c759414387b201da086c23507b2398c7368e39021a3ae411c82411d66484c752410d846a05d205cc2851f9501e689b928a80ef0cc421c843d0866110405a80bb046a151403b8ed91da63b7476580b91cc2043403c804307aa3b12086c383012e34d411a88c907aa139c26e85230a5604349be905f1d4652040948e37004208f41208eb125463ada086cec51db6025c69a9047260e2454758802d021a417c7518e850b3205e410d40b988663a5c0ac80ac80f316cc2e68ea9211e063a03bc439087a10cc22082350a8a01dc7dc8ff51fd63f7c1c1814309e213e405c80791d1102e604b8de70216417c79c80b90ce60b740e840b9846a411c48a8f7f047a05fc72d407988663c3c01f80b902b201e20a1c43d08663f7c21c8feb0706379c2208ff51f7202d4464814b24be16cc2e485c31f9e3d846f388d1004a3bd4166872704063dfc9098f3880ef08d421e8433016a10b42a281eb02da3ea47eb817100ee20b44688fc91de6050c16682e50de23d6c3938f768287234477988c11d06429c78540779fae10cc21e8dd5085a151403b887f122a519c08a8427028501de6ea82cd05ca0b743788f5b28ce3ddc983807707d210640288e5282e3025c6ea80770b6605c426f81db1eb6437c16682dd27a60eec10195a91e65076e26f82da82e33754468891502e23d6c17285cb004905c60fe88d11de6544c4608e8312223c2a0b6c1eb087210cc05a80bb09d20f540b68fb31f460e0c464804324be16cc000807d0da6429410090ad037a3db49098f2882db0f542748439086602d405d842d02e216cc2e485c30b9a05b46ef8fd31ebe009402182cd1d2601f20b6c42d086610e40b885cd0b6613a4468882d07aa02d405d8545281e14fc9c089a727d6045c0ed82cd0b66081485286d302da484c0f641db9ec63d6477e8ee7001e161473b928b1e3616640ed816c83db0b3410181ed1dde3bac021908f040d07b616681f31e5a1c9c78f41eb887210f42198441085a15147de8fe102e213a4468853f0cd219b4a1f82e50ba1079611c82371c72066c75241d783ae3abc909951d1d42090471a41d7846a08e411b8e351d42066e02d81f48133026471e92250312042c94541978706474c80b80a90031065611a8fd91f1e065472a824104723cd49098f78832b08d4a8e414b85c2069c0a587d0831f080485681bd1d62484c751417189d223241e88ddf006a0e1c31f40118c5e00420b6c07d1fda010c797413785ca21fa097c137000e141c35586670d264d349738e69025e0dac00c8335037e02b40b885db03e217f42d4862307be05b20b8ca15151e29ac53a81331026151c32d86bc825f04dc09792e70d56199c34980071cd23d9400c81bf03e214c42ed80ad151e29ac52e8a7513fa047c0da416d82da3e2c31b8fbc82db18c43198f84826f4d34355869308de3b0411a836106e23c1c150818f026e425c80f8e4d0076014c73e814d233904de9a686ab0d2611bc44c80ac82430cac4c5408f888e26ea046c0d5069a05c40828183030a202c9548324811711740b64087892e4daa035c08b032a021c1b0801b005a023490687cb0fde1ecc0cd86a525fa141c035838f238e23fc28c88328117022c046d575010d022e0ca808706c2006c04581fb03ad022e043808b246607aa045c1e5010f0654043808b032a19f4437408b8d4200b40ca408980d61a92043c1970fda1f2410e82210b62021c0f781370329021e0ca80870116023c044808d03da02a40bc87790d6a33e49de86651a8234f42269337101a048412693c6844348cc4529295276108760cb821d0fda08841118195030e246c94a8220844706540c387c9011e02342f89295124108863f682210f92023404785f1111a0ccc457422185f6220210ec19712e61fb410e81ef8f9248340f7421d844227fc10e8677066621ec35a422183f622bc195897311ad087648d892103f70654047808d2416066a0cbc1fb11c6023c04681970fda1f2447585f111c1065e0ca81970036)) (q (ReplayFast.packedGroup 6 0x19d41868d4d288a056406b806529f9063e2ea8a8a831b19d4517417d8cc609141b641758cee198432f867518de52241568141000a2a2a07dc6770cca19d46d58db71c8a1fe2067c677258645fc0f94009819e04fc00440dd8cee19e40ac81531a2a07dc69540d781ba34c2067c0d701f60b940678d5d02e334e4056814b8d66054c0a68cf5205a201a067c0d701f60b9433b8675001e02b4067802903e62ba46a28d2b02a6053466f902d1a31033e33a80d701f6003c1728009098e19dc33083cd298a4dcc22a80cf03e623e45a98ae91a8a337c6958d7111d235b2067c67501ae19dc0079263259a033c332917f1c8a411207dc00901ae033c33b86610cea19e43598db9259a003c07080290542498c53183cd298a02b408f80fb27ee0d4464990d128820054aa140e18cee19d40f980e081af035c0a580ce81af002433080d7227252fa06bc17101ae19d418480ad19ca3534359815902a603ec84a8d3082e3033c150829b10e219d418480ad19ca0db46a691bf02a634c209fc661297d033e067813f02e200a435980090cc209f49959517297d033e09f8171005216b40048675060a36ac33086b30036260c06782812622409a0b8c16d0cea0c1433b81f31ace1e9c0728b6b29c60cf46d5413f827e05b6adc82b0827f197c3328675027e09f413d9316827f04fc01494f910b246a48a6867703e619d4186944519fe35343d3816d01a504fe00486cf27ba4cac9c482350b66131c33a8679079a0c34a2287051a9a36cc6d78431225623a41e18dad1a621d9c09f86e1276a3ba4a7e40858cbe199433a827d04f209fc17b83211306331c6e24009810a19dc33a8a8b0012021408641418cee19d43bd410d8cea188c6638df481bb4cec67240278cea2a2a004c085005a188c6fa8027001200b43118df50cee03740a08cb481bb00b410c86790c4637d42ef828d0d66103c03587ed0f6e1f2454492fd1e4648141c780dd07e2525c2144027810a19e401686231bea177c966828d0cee365c013810d13fe32d46648cc5066619f486e8abd16121fb422c829118aa087c94e8e12821b19dc0868141858632da086c6790bbe00b4207806b0fda1edc79180dd005a17a4207806b0fda1edc2ce81e125fa0e3c3e485f3110a1b241998b9281bb31643968c56804f009c3028018804f00b46cb867713fe0434207806b0fda1edc148817d01ba009c3ac8c5b0c1a317a06ec40f005a27fc19982cd1b2e09ec0e28d8c804f036c01380f51a21009e13880db229a037407e8cf5225e37a401e88f7086a009a086c55b19750216042867900290216042810d0cea00a433b81f319fe51141868ae901a61e9c0a080fd1a9a05b60a9815f036234c46da8ff709ca15e20a0c65f0cca4a2417b801a821b19d433b802903e60a7c042862f0cbe199433c814b02da2a340568ae919be35846b3806706ce351417f8d6902be05041398d7309ca13a496a8d751ada04342dc879d1bd105b6014814b0cee07cc0078d770052052c33c94e302da276c4fa416d801e0b340428d8d005219dc069851907620d840b68c13201215140cf8273270650a4394811b0eaa208c4e9416d8c0611d478b414b8cea19dc0f983091ace2ba40c3857e810b00a404292b904f619dc33c82150422008401981290296337c67280d305ca336cacd8cdc829700a40b6800f029505b601486770cea2ba40568d671a3205640a782e51a51052e33b8db91aee0b9441e80d2810b02149bb41478c0e1f2c4018afa81c7038c12082928113022419782d0826f07642c8412d97ca0cac5ab4119a74601ba08bc00715dd04561978a3481130e94599406b8112003c0dc867f21ba01ac005864100d60454756800b092a003c86e820b027e19e424983a0822b01ac005800f21ba0454035800b001e1a9486e851b02362592035c06b001e43740dc867f0d4a0eb441f4089801e022208ac11b160501ae00786a521ba0a3a006c06b0019044e035956a821f01ac472410d80d60b8a06ac06b0f8502f60358856817301ac09640b580d64742054c06b0d85027603586f4813301ac05e409180d61dc203bc06b0ddd016e035907a80a330c43818c1e806b2bfca6d4025846a0cc403b810d006a05d4012809880630dbc8be4025887a151421c803107b2016c012866905d221fc29f4025887a151421c803107b208d402d80912a3a0274028813705ca24540ed802480a3151421e843900620f6402d82350122547404e80510baa02d40129467022a02a205ad4750153109ca374051887a151421c803107b208d4048951d1c8223cc05a891510fe0b3405c80a900a23d9a05cce431c9e010c8c140a98a8a10f421c8031260e10041ec8235012223cc05a803d04723dcc8dc91f0813b341c6ca82391b3d02461ec9047050a405c116903d006e474c05480912721016e11a8f8300b6484ca8e890b1e4d02460b685d480b73e0c11a8f6b1d7608dc0cd8f26806300c41ec8fa680630f647c680310226042c7788e8122ee3c22018c3d91f1a00c402d88d10a81016e1ec8f8d1ba608d426f84eb013a3dd411c82371ca23cc4048805b072d027684083d91ba6411ca3781410a5648e2018c3d91ba600dc0188023013a2184291810f028a051c1dd8426813b0f6411a809d09be13ac05c8f75208e0f7c1c640b98046374c11a8239046e39447989131031a) (ReplayFast.packedGroup 6 0xf4c00f80270cee19e40308ced06fa1b0420880798b0e0622013c6610cbe0a242e7802680c301840028ce3008a031c966807901ee44c424380db046a158c66e85770e7e06ac673407987a633ac0048cdf000a338c00b86770cea335c8b886e30ed2026c47e406187a633ac1bc80c70012337c0028ce3003e005c200841f19ae45bc371876924e623f467b85b302c5016666f859919d101161ec801f060e0f6400b86770cc2197c33a85cf151500ce0ea808f0465008e0138016803f005c33b86610cbe19d40c7401780120014022801f07b20f7c0278dcf19ea36a46ed91ef0da61d9400b84c72726467c2d9843d087e37cc8cd8df4802f007c67a800907be013c0028da923de1b4c3b280450cea19e400b85730a69005e1ec8ddb07be373c1ba8df3087a0efc1de85b309a634e403c81a70b66199400b828705e221fc10b937a803f198c0618def19ea002400f8023006500e600280011ace46546cc4033800a36a46bb83eb1bb603a4020807d0da61d9447e88f31bc5008e00f8cf5008a002400283d31b5235dc02780e900fa1b4c36a86fd214a1b848ca8d8d0066365c03d91f5004637d42f58de280670a1c6bb80051b5200cc07b91711a2100ce04a87bd237e49646f98d3902aa3ffc6a14023800a36a44339419080245bc688401f99ea011400480050d6616cc00f83d321b636a402780e900fa1b543a1803311920f446f1802306e600e440384ab073210042038d1101ee48f45ce900d04b500e633c93f68067002400f83d3009e33d46bb80051b5203a403e86db0e821b5437090db0b66019c02286610cca1acc26392cd078a12a440380c501ee016403080331bc636341bb8267033a06f405482cd0202503401c836116c2077c1178292818b35dc0028da90cee19d435982611a221b3c57483b1080245ba030c0051b5203a40198d8d04ce0674166940d06c20a4c07182351cda3442019c663297200cc98c401f99ea002400286b31b5235dc1f58ddb01d2010400f84c7095247dc4038de300c2031200fc3eb0b66011400f84731a4652e48c58016818f198c061c443088e14f2042c2c722dd019600280e901be3402022c0051b5233d400480e91b8601140278d5d06de01f436d8741216e08d4367404f80ca33a40278cde808b0f4c0048d771b86376c67a8041000a36a41348d5d0322011421b8de30d823c14688404599ea00146d480e901a900260228008802f363c53f4009810a002400b80050cee198432f867515161754854836f0619009e33b8026813716cc54540798892462a00bc0170012021400286770cea19e41ec8cf11b4a372c07491f10db61d0404d8d250f2e4a2c03c8d8b021608d41338d3705260d8418582cd0fbe356204dc0430cee19d454585b3079a026c69b814f0159026e0028da501a6269c6c582cd0185005e0568017018e33640ad8cdc802f19dc33c81f7015a057c0ae8d168013001433b86790d6600241ec90db19ea36a46f7804301d2005c40387971b1a099c8f786db0e824a2c03c810b046a34e414981570bdd005e00483d91bde33d40ae80ac8013021400286b319ea0fac6d48dcf1bb6010c1ba8017100e002469c80d301361b548f740d3800a19dc35981cd05ca0a04067cc6903e5026e0028da901d2376c330865f0cf217546c682751bea026c6cb918322b20b34080887f2961026e224882a802f00146d480e90cee19e43cb80791b1a4a2c11a91ef02021b548ac86e11b2e026c1268d10801300146d480e91bb6053ca4386d30dfa17046f98573002e0b3409c84c70011005e6ed80cf002e4e7c6c64017829e00146d480e9290e1b4c2e08df30dfa040c00b91d71bea466c6e140cf8cc2197ca1c95610ba9031e33b867903ed031633b867906fa10441dc404580c6001433b86790d6607cc23891f30772107c0224085810a36e2061c2671d2647ba042c0710cea19dc9318675005a290a038c00506e1019602180411ad5012e6cb823b1aed0016438800480530aa44b7401f8cea19e44cf40098cea19e40384005800a00240168db8801300a400286750612003c6ae81710cea0c341b38dc306120b3400486770d660b940a280651b1a007c9d1880704e640bc6bb8cf501ce1ff2014c00502da05f433a8309001e357433c8029296206840b840298cea0c240078d5d02da19dc08c93a302de04f4a188d771a72052c0694005800a19d405686770cf2021401481f301c22ba402580c319bd012e6a28675061219e402580dc810b001404286770cea498c0b6808d06560632061d1610ca5021633a80ad0cf235746dc814b061234e4025c1a1027a52c2002c675009619dc0428ae90052001406d80c315160432061c04b001219d433c83cb287211243cd8992810b012c061800501b619d405680090cf20314283849f1359001601486610cbe19d406c827b053600141868084818b030c014804b0cf21acc06d80c5035a542a062c0090cee19d433c8d771ae62a2c29a83cb0f3650e2061c04b0cea002433b867903e605d467f829f0f3a21b417c8f170f3614d46b9404b8cea002433b8679018a030c06380f901fa03d417c80d7054e0a84067804b015a2ba46a28cdf01ba05640328d18809719d433b86b300de06cc0ca80d307661acc67a8d5d1bde05640a98807009634e20cac6751aee359c007830881af03e40618009015a))) (q (q (ReplayFast.packedGroup 6 0xe432f866309fe47c436d87a50022232429e404b8cbe198c27f867908fe19d44cf8dec8073000c00286b3001219241e984830056008c31780410072369c6e68dc123e21b6c3a080458fee356a020c2e12582447201cc0030c5e00240118483000a1acc32480391a9e000c31780090046120c00286b30c9200e4095819f0082010c0228da501d209a445a802501a901166ae802300060014004847508fe352c021819f0c5e03a413491f101aa1b6c3d280110cee19d433c86b901fe15244b585e680830f4c6a8403987a6001407380391b3a372c966815f223a44846dd88ef0db500e600286eb1b4a4b348f8911d0db623bc6df402b80460024001862f000a1acc01c8d991b6e01c46a6848308fe01046da8567008a0f4c6d6864900564b3436d911d0e821fdc6d540459b6a36dc32f86631b5e13ec2658c208083120c0028d9900ce18bc35983d90c9236bc966843d223a00346d5403b81d21a0201cc65f0cc600ec01c84fe8077002400180210006002433a86792aa236d2011c0090006197c3318023007633c427f80208077002400186750cf25544011803980120f649b9402399e600146718009000619d433c86b3004633c4aa884c709d233ac036843d09060f7c3248ce9259a467c88e876f19ce09a40cf809d01da3372011c00519c6000c33a86790d66008426384a919b2042ca40928b19ae098466f824108fe2282010c6750cf211fc4cf4017800a067c05a807704d235f2004c003000a3b22001c0090006001400b85b3004600846718d911afa4a4485690a50da6001433b86791fda01f46b2803b007e4e8c0948d1a8043008c00b85b30012000c00286770d6600e40f993a3046a31a401081bb00824a440258d8904ce464c86490a50e7a1b4c14983610089012e00292910d6619dc0f98c690376008411a93a3003216cc33c863700960d84027807d007e04a4403404f8da61b6c852874123260a4c1328d7a809719d435980050cee07cc63481bb00424e8c2d980450da642948c9830d0001011633c807d007e04a4a7e40418032000c0224023804644240e783b523e5008e00b85b30012000c00286770cc2197c33a86790d66006401c8da319c635946be8041037a17540118da9046a098409f8d5f0e420f1c36985e10b3242945318a6f1b3a080402e83d501760ee46d284010a124aaa01cc019000600e4022ccef0c6e33d201cc0090032000c01c8d890c6e363201cc017003200e402085b32b26465201cc0031ae218dc6bb4023802e16cc0048003000a198432f85d10baa006401c80230c6e33bc6c48d71252253fc8ca40238cea19dc00c86cf000a1acc6b28ae907621784271842500460f546d240398cc2197c00480170ba2180c00285b3000633d46d48de91b1a35dc0a09291232a4324a71900b182610cc05a4017800619d433b8a8b1bd200146d480190c6a188c6fa40098006001433b86750d6607f40048a8b257a36a46f48017003e35dc12d8ae913ce278c4f086350f61007e00286770d66073406740178cee08d40f9804a8013002467a8009002e007c00186770d9e07cc2d994390c0637a46ed81411aee10c4037804129c6100416b94952555005e00b8009000617346f48df50c6a006200fc00919ea00246ed8017001216cc00180050d6637a41f4801f04c235dc360804123de378c8a89134802f00240028da88013002433a8005061244041864009800a36642d980030012006431986371bd617346ea83e9002e007e03190e4802f001494886770cea1acc6b8804123f6377c3608d0b04c209041608ae88013000c67786370031000e0048017008a007c1f5800319e201640114003808a005c00f83eb001200140018da51aca36742cc80238cee19d433c8a8b150a296c1e694788007011400b801f07d6002402786770cea19e4074807d0da642940018023151616cc1e6899f08e600e45428a6314a60e546b591951b0500e633a800f00de0c1401c40238006002400f804f01d2005c03e86db0f4a01141f586770cf2008c2d98315079a00643198d791ba216641f385e2800700240228d73002e007c6e585990cee19d4001401f808a007c4798de1008a007c67880051b4a00246b9804107a6375c70885b30045007e1e9800500c201e400f8085004f039c6a5401f8012019400b83d301ee19dc33c807b21ea01e4030801f004e4b34054804123de026c36c8719018603146ec81c71aa503160478182818719e49da40a987a619e46b68d490135019603c80610012005c1e98065010a02a46b68cfd007a026a054c04123de1b54370809b22e2341a04dc6770cea026c70840858012005c00286770cea367c6b28041013647ea03dc07900c2002400b83d3003e009c02292cd000a19dc33a8679080211cc234841f0b2601940c5807b1b3e359402091f723f6131c13685db005101ee032807b1ada33f421b803d01aa38448fb826b04d216cc2658d791ad2466c6ba407b808247bc36a86e122de341c70885b30b6a189c689407980c2002400280790802104420f8d6f1b420214684407980c2002400b83d3003e009c96680050cee19e403c80f70d8201746e98d6f1b420ee402091ef06e61b4c36c87650e3249cc6f28449090e036c2b1818b2206355203cc0610012019400280791ade36846848fed21ee45c203cc6770cf20df403c4061802e) (ReplayFast.packedGroup 6 0x1edc96b81e1001a01ba022c725030e01ac3f590050fda1f241668361008a012c029858329c619f43038b130da2491c5cf8545033e072c1f886c5091214f2029c725008a013e0c389ff065625cc565404b808a1c940c3806b0fda1edc007850f25ae2c42022c04500960ccc09a94e280970ccc5004045a9ba1c940c3806b06661fac80287f30d9a38ac2a28a01036e11642bc811a80874a5402190970c4a06241d5805300e9010e021836f009606fc0108e8d06e24b340278a8b00b60164240804480b306fc0218021009e012c1b78e8d1516016c1b892cd2abe0112027c04306de012c1b883f5009e016202dc1bf06e20f2c2e981610611016602585570086557c1b792cd01d6010c0df93ce809f15cc0aa80ac8097010c0df836f06e24b342bc848108da0116075830880870a8414d802704aa06149668173090a219429c85788083158c015403f8a56001a01ed5c5146d008e907905b2afe110413580228007000c249403b80060e2201cc003109500ce001930e8063000c322402b800654d2014caf514b5009e00186b4804b0ccc55a4023a41e4e6c002819300b5008600191f8803f122c08893ac802f0d140d787530225005686a878d29b5004e86e87eb200a1fcc366867d248e1cb4a5d8aed06860d0405e401193fe00b4418400d800646c2004c0032021001607881af0ae1000e33c80150012003400180050d66193c32480cd22aa120c01c40098022002400986650cea005c0778024802f00140088d9b002636041338ce701d2000c31786770cf20d8414c873d0dae47bc7f6803f1ad207dc68f40118cca004419180090006197c009800d000a19d435986630c9e24ac2a1886709ca0bfc00b830900e1002633280210006002423f800d0026197ca8281a905fe007a010c00d0006002423f84472a6d0046006853b0022024c0068003000a1acc327864909060a1404740118022198432f80130baa19d40108ceb19c2009c67a40218042000c00886610cbe004c2ea800d009655040118665000a1acc12d89a48047001433b867900c611c40f992cb015e1f4a010c003000a3b2400681a500060044330865f002617540118093000a19d4241808f04c600846cf8da91afa009e2dc80f28043000c23f800d2a0a131c008801301d200846c28d83115a361a011c03f008600f4690817f1a09008607480030c5e028c8f786db0e8221ca009c0130006002423f8483001a111c2a280050d661924144803920fa0dbc01880fa803f000c23f800d088e001433286750cf20d4ca9b836f002e007caa88dbe803f19e433b8675005205242078120802f19dc33a87f88027000c00286b30c92000c004847f090600342238665051200e400980950065004e0068009088e000c23f848300720a243018545000a19dc33286750d66007c190825b00264b34007808f15d205846a28d3b1aca358c6b4836517c1004e6bb86770cea0082008c0050026003422880030cbe199433a86790d66193c324915509060f64008803919e2336c673802b19c20bfc1678a188027003422880030c5e001435980170012120c23f83d907a619240118039002636ec6ce8d3301d2055c89086db0e821fdc6a84013802e00241ec83d3004600140138d2f02ae00342288003090611fc35986490072366c021807f0da61bf4852802b1afa475c00981fe804f010c006845100060024241847f000a1acc324803901d2009c03e4039851607a2013c6db002e00241ec83d30046009c015c003000a1acc88a8648804f010c001847f0c5e197c332867505fe009c6c68d2d1b02055c134803b052a0d8411a802a804f199432f82ff0e8203a402180030c5e099c051829906c2009c0ab917d1a61009e07480271a72175c6e140278e82000c31780e904ce0a641b082350cca197c17f847f0cea009c015c0a7005a260a013c675004b0c146d54023800600143598649090600343178dcb1b4a47c496686db1ffa1d046df87f71ab100865748c1329c5005e00180051d92004600684f50352000c00286b308fe192a006c02b00460024001862f000a19d433c86b3090600341ec83df0c9200446d38dcd23e21b6c3a0801726e6554200bc0051b4e01040228dc080230014359864907be0f6428384830c5e19d433c9551098e4dcc0958041002236746cf8d9b06ea10f41de8769004e067c033800521d6005c6c882e505010046008843d004236ec8cf915123e1008621e80e9033e09a4087401181d2019c6e38dbd23e2067c13486d7052a009403b400d80060024331865f002213ec01080390022000c01180670c5e00146f68da51b7e375c21e800d1ab1012e00280030d66192201cc0110012000c2418023000a1acc9668649223a012c69b8ded1ab2375c0a980392249012e00880030012198c32f84fb004100e62e086d2802300240018011000a1acc324828b0cc64b34106879c8023197c331803909fe0024001847f0cea19e4008899f1b7d004632f8663007213fc001800907a611fc33a86790022267c6e540118006002401180390096067c32f866309fe11d423f8067000a19dc33a8679008600446f78d391b5213340ab8029026e03a41348395222e31b452c86d30a920242008c003001200e4025865f0cc613fc23a847f000a19dc33a8679002234bc6d284cd005204dc1ca8c6b001e103a008c0230006)) (q (ReplayFast.packedGroup 6 0x27e400385071cbe4bbc22c816a802b000c4ff8583006624dc0df89f9000e141c2458395206a1e243ca801500361a3c82192e10a8a0ae45a0803102ee539200dc003269a2cba00ac0030066001c28390350f161eb43c48795037e27e49a68395006a122c2c189370d0e151c00a81c9003615b4821856f09ae09dc0c88619062204240e082bb08be223c04c4033806627da01bc003001200e401b81bf00562a6c4fc8937269a017a01cc003037e00ac0834037800606fc015800900662cdc1968aa2806700fc001403180e6000a017c003042a00cc33693da805b1a3c09982b7117a1d3492d82d2804f2de45a88ba100ea2caa00ed2e70005004e08b8002801745cc001c0130016000c020400b8016018a00dc48b0d0e1b12008c6f30a85002e19980030016004400180308023000c053400b80b20cbc016400382f206140018043003a02ac05280110aae002c2ac801a8017000c021801d01560044052800a802305dc022853e8017000c02180130012155c3a5804b00b5000e0158021252a000c005858302f200e4013809f283a481c0238879009e0cd401788370a86151424486710f720c9c10c880500260adc008402f809e0cd40bc8027013e481ca0e800b00720fc404b940f27ce50845b0806b07fa113401b81770cd219b401793230bb1013e013800b02f200e419186710a8614fc01b83f10a8a2d3c035402782f2009c028804f064901460bc80390096013e127818480970cd40058179064e19c4335866f057a150c29f83f1281e012c4419421050e176403540398042014c0bc802b00720174a0e9207006e19c41938083044e0f2c42e4037813e481c023941d0a8614fca0793e715a2113401b858f28960d4a023c49d008e14fa01cc04f02f201ac94a80030802008402880390016018402b87db07e24b24032404f8056013a029c053065e004a02bc00300d61604028803900c21714417404b864e0c940d5926a808f157c2ae907c8073014422e804a806325cc01c81050ab200c41154039815a01b41848047000607cc0338e71212a00e40bc837100ae03e40384047a46605e40238184806300c42bc406d837e01dc056806d023e004a023c30906e2009c07a8255008d01de08e808680eb14442a3833d034501ce298800680e3010c97b406f8a1a02c202dc32f00a5010619580408017002caba805a8007000c542406d8006298a035c0031519019e0018ae880cb000c2594063800627a2030c003198d0176001893280b7000c61b405980062b82029c003187901460018cd4809f000c630404b800632ca020c003145d00b60018aae8027000c501400b8006004c0168cd31252010c0bc8973195a027c9038bcf001602ac4ff93f52462036c09380ad016e3214a538c9c8017000c009802d1252002c05f8c19044e1292005c003005a004c0bc8021018215149038cd1008632b44b98041150a334c494844d16c250c462e845d0d0a002c5464045894600ba020d295005b000c969401baa4e036a009c00321ae3022008c003179e2f4c3038bd4801f0a0410995652965002e0bc809f266e03440bd83250ce219ac271820f244e050ca188ad08007000c94a800f0016158c053400380062a1c009800f0016000c0088179005a1df400d833514760c940c2910900dd00b62a28547253229a200dc01320c21fac802800f00061df4443833520b2284a009c00b0006191a008c00f0082002a007c003001e2e5c831400f80062e5c4fd400b800600444fd956700060044009800b001e010c54383b1150220c400680188023004c005801100860b7a008d2330032002c36782350022002c03587eb200a0cbc50289ff0cfa491c1b1872c802301ac3f590050fe61b340078841148a28fc33e80108027000c0cc8a728023520c923872d2976067c13480bc8017006c001800b13f6281491980110031002e00d80030666002c539804313c1002e199801b06c24a544ea883513d648cc00c802d00262792001c04f092e103c025806b0fda1edc007804f00a2049c092800b097a0e3c97e90a10005002e027804500160144029812529a24b74a9e40538096319a028c04f009601ac3f687b7001e130c1c792fd0c5a27fa025c06b0fda1edc007804f009601bc0f085a1071e130c0e9811d0cb1000e4ff8bdf065e000c619404f881e012c027806b00a6014402d87ef01120af402e806100c62d8c02c40638cfa051a030cc1d14010176aba8c0c80b701ac3f687b7001e38cc328805a80a3014c03587ed0f161edc007805104860e5471982090ca20b240404051809601bc025800f00d61fb43db805103c24b5c4b98be880b3014c007804b182204c44cc405180a6013c03587eb200a1fb43e4804b00b2014433e805b00ba0ca4607924706261b4202ec3291819016e03587ed001e0e54148808080a3016461c80590096003c03587ed0f6e165497e832900a1016686b806b0fda1edc007804b02a1014e029804b009e31140968c490cfa01ac3f782bd028e310a029c04f00a601644b98c1a80b3014c4b98a352aea25cc51a806b0fda1f240648ae280a7013c03587f30d9a003c022869d278a126c021807300a60d545b8405380d61fcc366800f009e126c34e8045278a010c039832b17e652f45f6404f80420112025c009008b011417d8045009e1c92022c0450e4a061c007806b0fda) (q (ReplayFast.packedGroup 6 0x14056811f000e003401b8029004a0054002800d001e0192002c00513f6003400489fd006e00ec00a800d005227dc4fa89f90c1602b2004c001001a00a44fb805700c2002c03189f9015a009c00a804b0362141c2a38b5d249e15bc3c583350f564014a1b8603284a00bca6d905900d100169198000800718bc000c0ad002a0004008811f0061000601480150022000401d8005066a00bc000803b13f200440028009000600640264003800200ec008800500120cd482c82d9007627e40d880010676000c59f4009866a2df4029833b005900164fc811d0026001400b800916fa0cf4029400993f2002400cc0410091002600489f8802f2cbc01f8b230362000e05989fe80030004001400980ea0ca49968b40800700540048011000627e45d08b6d0a2e005c0148b788013002400c40179e0205349274009801a000c014801513f2005c22c83a90011005e09d89f68013005422e801d16b22d5c0d892508007000c01182828007000c00b800900462c8a00bc023165d002600a800900462c82004c9ff0d0e002435d806127b1002628688010f1600240118b1f206a4a545934013802a007c5b84011800e009400a801713f2004c01982bd000e0034015801b092227d430580108057005400b801b0026018402b8033007a27e415e81b1001a27d46548011802227da009c017000e00944fc803d0362004c0158043006a32a49e14043802a032a01ec017000e00f4024805b002a014401289f90056014c020c1350c1500f64b18015000e00cc00b8b6d1742006c15e803d004a27e4926801116f100f619a90590065005e00b803b804600ca00bc9a3007a0cbc0038033002e258c15e803b00230104008403b802a01440b38066802f0054195803d065e014400680010052014c00786870a8e4934309861124ae01bc0c88016802312740bc854300760042020c0af06ad00de30a95750c2a011a003c0590065000600082cd000d00d62d58052803b00740274033800e000200ec45d00990066a4f804a801f0cbc02991bd00a1000600c801d00be0174015805500660194035805300a2012c000904f0159000602e85070086010401f868b06564eb401a8789001e40143ca800109aa16f4a1b803680d7017c019806500ba01540158507015a06c42b787ad0f1601ac4f68a0f275a2832035c05d0a0e02b40d8856f0f564014443800c8067017c0198064807b0cbc01e403380ba00ac00685470065017e02f805c804f17e400d4005800a009a034c0050111019e002851480cb001432640039156000a031c003000a2bf2030c47b0005017e299800280bb1ac4001405b8e9e000a02cc6950005015e348800280ab14c40014053800a28da028c0051469013e0028b42809b00145a8404b800a27c2024c00516a9011e0028a3e808b001461a4043800a2ec2020c00512fd00fe0028b1c807b001451c4039800a2b6a01bc005176900d60028ba48067001401e4031800a0452017c005146a0ca482c8b34805b416459b402b8a56000a014d05100050096a1180028047222c001401f800a28d419e8b20803700143674019a496000a00ac003000a14c40ee400d800a540a003c303000b001400c8021004a268a002c0030062001400a803f14ae0cac5108003000e141c0028031004a29640158a4714be022c5324005802a060400d9295000602b400d80150656003418080290086002400287dd0006002400a80070a0e41543c587ad005a00fc00f845d1492529c52a401f80860054533801f0b0629da002c0030036010c0048015065602b40038507005241543c587ad005a00fc3c786cd0f120ccc317800d06021a9c1b080330c7218f40028603051a0f941ec83b7005e048c7ab85d3006a42f453a8023149900d6001800d0602001c2838a15079e282a019c003007e02b400d8029001a0c040198a0f142206d450d403380060054003850720aa1e4c3a48033056e4ffc2cb92e1003e1a2453840338006003418080150b320e549ff8a0a800b000c01f800d0602001c00a850700620d8474586390c7a23049fb81f704d63b6c2c38f3b00d216947ea81e703c6008c4628005072602e4505402d80060024021862f000e141c5398a271496483ca6b81f080530054195800309161224014803f144500a69eb800902f2023404f92070a8620a40084025837e000a00dc003037e000c00a832b007e059400a832b0142000c00a83330656003418080070a0e006c9d6878b0f5a00945598abf0056151c9078ab4804b0054a5389ea80370054053832b06662b12006c02500360db41b8827d001a570c1564025825e000a00dc003025e000c00d81bf014d006e001836d06e209f49a690d2801b000c01f934d001a0124734801b015a39a400a8247000639a4a3e81f3002a00c401280e5141a047c73893f70b0e3c941998395157100960f98015006200b409980291d3d006e00a8169002a009400d833315cd0096012801480370054018802d15c9005601b89f3000600cc49b81bf13f2005401a947d269a2e44593801b014e013201ac003006a06fc02a800313fe00cc0df89f9000e141c0458336806b000c00a89ff006606fc4fc80070a0e00d40459295172100d600a92951719005600189ff006624dc0df89f90062001c283801516e2022c5b6801b269a2c8405395631669006e0018033037e) (ReplayFast.packedGroup 1 0xa0cbc00180010042268c003800500c2011401083330071001e00a80050062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31554 : (runProg 6 (evenMask 217) (s31554,get4 s31554 0) p31554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5085 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z5574,Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R Z6746 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4239 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1167 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2074 100),(R Z5782 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3021 57),Z7152,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨Z3425,(R (R Z7446 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z4812 u76 76) u127 127),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R Z5398 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6414,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,(R Z7688 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5105 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1966,Z5618,Z1966,Z1966⟩,⟨Z2858,(R Z6844 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z271 u14 14),(R Z4294 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1222,(R Z5198 u90 90),Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z5814,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7208,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4691 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5317 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2269,Z6138,Z2269,Z2269⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z742 71),(R Z4857 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1739 100),(R (R Z5416 u90 90) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6510,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3752,(R Z7740 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4137 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5124 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5710,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,Z6964,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z319 71),Z4386,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5222,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,(R Z5861 u127 127),Z2186,Z2186⟩,⟨Z3318,(R (R Z7255 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z538,(R (R (R Z4758 u20 20) u76 76) u84 84),Z538,Z538⟩,⟨Z1571,(R (R Z5339 u90 90) u127 127),Z1571,Z1571⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6270,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z819 1),(R Z4886 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1789 u36 36),Z5479,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2635,Z6590,Z2635,Z2635⟩,⟨Z3786,(R (R Z7764 u28 28) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R (R Z5154 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2052 u36 36),(R Z5752 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2951 121),Z7048,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4455 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z5245,Z1373,Z1373⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨Z3373,(R Z7288 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z569 u28 28),(R Z4781 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1606,(R Z5371 u90 90),Z1606,Z1606⟩,⟨(R Z2452 u127 127),Z6350,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3635,Z7623,Z3635,Z3635⟩⟩,⟨⟨Z864,(R (R Z5067 u20 20) u84 84),Z864,Z864⟩,⟨(R u100 Z1857 100),Z5519,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2677,Z6658,Z2677,Z2677⟩,⟨Z3833,Z7826,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,(R (R Z5089 u20 20) u84 84),Z954,Z954⟩,⟨Z1937,(R Z5582 u117 117),Z1937,Z1937⟩,⟨Z2828,Z6760,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7163,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4614,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5303 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z3439,(R Z7468 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z4820 u76 76),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5402 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6430,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,(R (R Z7695 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4036 u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1060,(R (R Z5110 u20 20) u84 84),Z1060,Z1060⟩,⟨(R Z1975 u110 110),Z5623,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6852,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4307 u90 90),Z289,Z289⟩,⟨(R Z1229 u84 84),(R Z5203 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2140,Z5841,Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),Z7222,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4716 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5322 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2274,(R Z6174 u80 80),Z2274,Z2274⟩,⟨Z3503,(R Z7526 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R Z4863 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1749 100),Z5429,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2607 u116 116),(R Z6526 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3757,(R Z7749 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4147 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z5139 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z5716 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6994 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4402,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1305 30),Z5230,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2191,(R (R Z5865 u117 117) u127 127),Z2191,Z2191⟩,⟨Z3328,Z7272,Z3328,Z3328⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1580,(R Z5345 u90 90),Z1580,Z1580⟩,⟨Z2409,(R Z6302 u80 80),Z2409,Z2409⟩,⟨Z3570,(R Z7590 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z827 1),(R Z4891 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1796 100),Z5496,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,Z6610,Z2656,Z2656⟩,⟨Z3803,Z7777,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4183 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5159 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z5758,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2956 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4466 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R Z5264 u117 117),Z1377,Z1377⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4785 u76 76) u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5376 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2463,Z6366,Z2463,Z2463⟩,⟨Z3645,Z7639,Z3645,Z3645⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5071 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5538 u117 117),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2732,(R Z6682 u116 116),Z2732,Z2732⟩,⟨Z3854,Z7831,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3988 u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5095 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5607 u127 127),Z1951,Z1951⟩,⟨Z2833,(R Z6789 u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1198,Z1198⟩,⟨(R u57 Z2097 57),Z5799,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7169,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4659 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1448 30),(R Z5307 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2249,(R Z6094 u116 116),Z2249,Z2249⟩,⟨Z3446,(R (R Z7481 u80 80) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R Z4832 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,(R (R Z5407 u90 90) u127 127),Z1718,Z1718⟩,⟨(R u121 Z2548 121),Z6450,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z7717,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4046 u76 76) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5642 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,(R Z6879 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z296,Z4314,Z296,Z296⟩,⟨(R Z1233 u84 84),(R (R Z5207 u90 90) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2160 u58 58),Z5850,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7233,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z499,(R Z4731 u127 127),Z499,Z499⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5327 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2282 100),(R Z6194 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3519,Z7546,Z3519,Z3519⟩⟩,⟨⟨Z777,(R Z4869 u76 76),Z777,Z777⟩,⟨(R u100 Z1753 100),Z5438,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2612 u116 116),(R Z6546 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3762,(R Z7753 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4154 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5145 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5739 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z7016,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4414,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),Z5236,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2204,(R Z5869 u117 117),Z2204,Z2204⟩,⟨Z3341,Z7277,Z3341,Z3341⟩⟩,⟨⟨Z550,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z550,Z550⟩,⟨Z1585,(R Z5349 u90 90),Z1585,Z1585⟩,⟨(R Z2425 u45 45),(R Z6318 u80 80),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3608,(R Z7594 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4903 u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R (R Z5505 u117 117) u127 127),Z1817,Z1817⟩,⟨(R Z2661 u116 116),Z6626,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3823,(R Z7792 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5769,Z2064,Z2064⟩,⟨(R u121 Z2963 121),(R Z7085 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4561,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨Z3386,Z7377,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4790 u76 76) u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5381 u90 90) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6382,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3661,(R (R Z7650 u28 28) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5549,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z6698,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3861,Z7839,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3998 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5100 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1957,(R Z5613 u117 117),Z1957,Z1957⟩,⟨Z2839,Z6802,Z2839,Z2839⟩⟩,⟨⟨Z247,(R Z4280 u90 90),Z247,Z247⟩,⟨(R Z1207 u20 20),(R Z5193 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2117 121),Z5805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7198 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4671 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5311 u127 127),Z1484,Z1484⟩,⟨Z2258,Z6114,Z2258,Z2258⟩,⟨Z3472,(R Z7491 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4837 u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),(R (R Z5412 u90 90) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2576,(R Z6494 u28 28),Z2576,Z2576⟩,⟨Z3725,(R Z7734 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5120 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6913,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5216,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R Z5856 u127 127),Z2166,Z2166⟩,⟨(R (R Z3232 u61 61) u64 64),Z7244,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z4753 u20 20) u76 76) u84 84),Z517,Z517⟩,⟨Z1555,(R Z5333 u90 90),Z1555,Z1555⟩,⟨(R u109 Z2334 109),(R Z6226 u116 116),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3545,Z7557,Z3545,Z3545⟩⟩,⟨⟨Z783,(R Z4874 u76 76),Z783,Z783⟩,⟨Z1763,Z5461,Z1763,Z1763⟩,⟨Z2623,(R (R Z6562 u28 28) u116 116),Z2623,Z2623⟩,⟨Z3778,(R Z7759 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4163 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R (R Z5150 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R Z5746 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7023,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4434,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2213,Z5958,Z2213,Z2213⟩,⟨Z3355,Z7283,Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4773 u76 76),Z557,Z557⟩,⟨(R Z1602 u127 127),(R Z5364 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2431 109),(R Z6334 u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3613,Z7607,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5060 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1849 100),Z5511,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2665,Z6642,Z2665,Z2665⟩,⟨Z3827,Z7819,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4226,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5175 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,(R Z5773 u127 127),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7103,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4579,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,Z5282,Z1390,Z1390⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨Z3415,(R Z7407 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R (R Z4796 u76 76) u90 90),(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u1 Z1672 1),(R Z5387 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6398,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3671,Z7669,Z3671,Z3671⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u109 Z1899 109),Z5557,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2813 126),(R Z6733 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,(R Z7849 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1925,Z5575,Z1925,Z1925⟩,⟨Z2825,(R Z6749 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u100 Z180 100),Z4243,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1169 71),(R (R Z5180 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2075 100),(R Z5783 u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3022 57),Z7153,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4602,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5297 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2240,(R Z6062 u28 28),Z2240,Z2240⟩,⟨Z3427,(R (R Z7449 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z4813 u76 76),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,(R Z7690 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R (R Z5106 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1969,Z5619,Z1969,Z1969⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6845 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z286,(R (R Z4298 u90 90) u117 117),Z286,Z286⟩,⟨Z1223,(R Z5199 u90 90),Z1223,Z1223⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5815 u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7210,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4711 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5318 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2270 100),Z6150,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3498,Z7518,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R Z4859 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1740 100),(R (R Z5417 u90 90) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2592,Z6514,Z2592,Z2592⟩,⟨Z3753,(R Z7743 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4138 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1090 30),(R (R Z5125 u20 20) u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2007 71),(R Z5713 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2914,Z6975,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z320 71),Z4394,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5224,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u110 110),(R Z5862 u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,Z7261,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1572,(R Z5341 u90 90),Z1572,Z1572⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6286 u116 116),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3559,Z7581,Z3559,Z3559⟩⟩,⟨⟨(R u1 Z821 1),(R Z4887 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1790 u36 36),Z5488,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2651,(R Z6594 u116 116),Z2651,Z2651⟩,⟨Z3789,(R Z7765 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4177 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5155 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z5754,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2952 121),Z7049,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4459,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R Z5246 u127 127),Z1374,Z1374⟩,⟨Z2221,Z5986,Z2221,Z2221⟩,⟨Z3375,Z7289,Z3375,Z3375⟩⟩,⟨⟨(R Z570 u28 28),(R Z4782 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u30 Z1608 30),(R (R Z5372 u90 90) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2454,Z6354,Z2454,Z2454⟩,⟨Z3641,(R Z7625 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z873,(R (R Z5068 u20 20) u84 84),Z873,Z873⟩,⟨(R u100 Z1859 100),(R Z5520 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6666 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3835,Z7827,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R (R Z5091 u20 20) u84 84),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5586 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2829,Z6761,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4250 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5184 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5787 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7165 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4615,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5304,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2245,Z6082,Z2245,Z2245⟩,⟨Z3441,(R Z7469 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4828 u76 76),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5403 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6434,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7696 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4038 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1070,Z1070⟩,⟨(R Z1976 u110 110),Z5638,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2876 u127 127),Z6866,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4308 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1230 u84 84),(R (R Z5204 u90 90) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2151,(R Z5846 u127 127),Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),Z7223,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4719 u117 117) u127 127),Z493,Z493⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5324 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2276 100),Z6178,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3505,(R Z7527 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4864 u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1750 100),Z5433,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2608 u116 116),(R Z6534 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3758,(R Z7750 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4150 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,(R (R Z5142 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2928 u128 128),(R Z6997 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4406 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5231 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨Z3333,Z7273,Z3333,Z3333⟩⟩,⟨⟨Z545,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z545,Z545⟩,⟨Z1581,(R Z5346 u90 90),Z1581,Z1581⟩,⟨Z2418,(R Z6306 u80 80),Z2418,Z2418⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4897 u76 76) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1797 100),(R Z5498 u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2657,Z6614,Z2657,Z2657⟩,⟨Z3805,Z7778,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4185 u20 20) u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5160 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z5759,Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z7078 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4467 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨Z3382,Z7338,Z3382,Z3382⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z4786 u76 76) u90 90),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5378 u90 90) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2472,Z6370,Z2472,Z2472⟩,⟨Z3647,(R Z7645 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5544,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2735,Z6686,Z2735,Z2735⟩,⟨Z3858,Z7833,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5096 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1953,Z5608,Z1953,Z1953⟩,⟨Z2834,(R Z6790 u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),Z5800,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),(R (R Z7192 u28 28) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4665,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1449 30),(R Z5308 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2252,Z6098,Z2252,Z2252⟩,⟨Z3469,(R Z7483 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4834 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R Z5408 u90 90) u117 117),Z1720,Z1720⟩,⟨(R Z2556 u117 117),(R Z6454 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,Z7719,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4047 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),(R (R Z5116 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5643 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2885,Z6880,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z305 7),Z4318,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1234 u84 84),Z5208,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5852 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7234,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z503,(R Z4732 u127 127),Z503,Z503⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5329 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2285 100),Z6202,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3521,Z7547,Z3521,Z3521⟩⟩,⟨⟨(R Z779 u14 14),(R Z4870 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u100 Z1754 100),Z5441,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2613,(R Z6550 u28 28),Z2613,Z2613⟩,⟨Z3763,(R Z7754 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4155 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5146 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5740,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7017,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4415,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z5237,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,(R (R Z5871 u117 117) u127 127),Z2207,Z2207⟩,⟨Z3351,Z7278,Z3351,Z3351⟩⟩,⟨⟨Z551,(R (R Z4768 u76 76) u90 90),Z551,Z551⟩,⟨Z1590,(R Z5350 u90 90),Z1590,Z1590⟩,⟨Z2426,(R Z6322 u80 80),Z2426,Z2426⟩,⟨Z3609,(R (R Z7595 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),Z5506,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2662 u116 116),Z6630,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3824,Z7803,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4200,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),(R Z5770 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7091,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,Z5275,Z1386,Z1386⟩,⟨Z2232,Z6018,Z2232,Z2232⟩,⟨Z3388,Z7378,Z3388,Z3388⟩⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R (R Z4792 u76 76) u90 90),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1659,(R Z5383 u90 90),Z1659,Z1659⟩,⟨Z2485,Z6386,Z2485,Z2485⟩,⟨Z3663,Z7660,Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1893 u45 45),(R Z5550 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6702 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3862,(R Z7844 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1032,Z1032⟩,⟨Z1960,Z5614,Z1960,Z1960⟩,⟨Z2843,(R Z6808 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z268 u14 14),(R Z4286 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1210,(R Z5194 u90 90),Z1210,Z1210⟩,⟨(R u121 Z2119 121),(R Z5810 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R Z7199 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4679 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z5312 u127 127),Z1485,Z1485⟩,⟨Z2261,Z6126,Z2261,Z2261⟩,⟨Z3475,Z7496,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),(R Z4849 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u36 36),(R (R Z5413 u90 90) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6498,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3727,(R Z7736 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4127 u20 20) u84 84) u90 90),Z35,Z35⟩,⟨(R u30 Z1081 30),(R (R Z5121 u20 20) u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1993 7),(R Z5651 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6931,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1256,Z5219,Z1256,Z1256⟩,⟨Z2177,(R Z5857 u117 117),Z2177,Z2177⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7250 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R (R (R Z4754 u20 20) u76 76) u84 84),Z518,Z518⟩,⟨Z1557,(R Z5334 u90 90),Z1557,Z1557⟩,⟨(R u109 Z2336 109),Z6238,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3546,(R Z7559 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z811,(R (R Z4875 u76 76) u127 127),Z811,Z811⟩,⟨Z1765,(R Z5463 u127 127),Z1765,Z1765⟩,⟨Z2625,Z6570,Z2625,Z2625⟩,⟨Z3780,(R Z7760 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4166 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R (R Z5151 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,(R Z5747 u117 117),Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z7027,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4447,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2214,Z5962,Z2214,Z2214⟩,⟨Z3357,(R Z7285 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z559,(R Z4774 u76 76),Z559,Z559⟩,⟨(R Z1603 u127 127),(R Z5366 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2434,(R Z6338 u80 80),Z2434,Z2434⟩,⟨Z3620,Z7613,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5063 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1851 100),Z5514,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2667,(R Z6646 u116 116),Z2667,Z2667⟩,⟨Z3828,Z7820,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4227,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1161 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5777,Z2071,Z2071⟩,⟨Z3018,(R Z7133 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4582,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨Z2236,(R Z6042 u80 80),Z2236,Z2236⟩,⟨Z3420,(R (R Z7413 u28 28) u80 80),Z3420,Z3420⟩⟩,⟨⟨Z637,(R (R Z4797 u76 76) u90 90),Z637,Z637⟩,⟨(R u65 Z1689 65),(R Z5388 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6402,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3672,Z7672,Z3672,Z3672⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u109 Z1902 109),Z5566,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2815 126),(R Z6738 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z7852 u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,(R Z5576 u127 127),Z1928,Z1928⟩,⟨Z2826,(R Z6754 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4246,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,(R Z5784 u117 117),Z2076,Z2076⟩,⟨(R u57 Z3029 57),Z7155,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4607 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5301,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨Z3428,(R (R Z7450 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z4817 u76 76),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5400 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6422,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3692,(R Z7692 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u76 76) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R (R Z5108 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1971 u110 110),(R Z5621 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6846 u28 28) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4303 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1224,(R Z5201 u90 90),Z1224,Z1224⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5839 u117 117),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7211,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4714 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5320 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2271,Z6154,Z2271,Z2271⟩,⟨Z3500,(R Z7523 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z4861 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1741 100),Z5418,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2596,Z6518,Z2596,Z2596⟩,⟨Z3754,(R Z7744 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4139 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1093 30),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2010 71),Z5714,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2920,Z6978,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z321 71),Z4398,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5226,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u110 110),(R Z5863 u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1574,(R Z5342 u90 90),Z1574,Z1574⟩,⟨Z2401,(R Z6294 u80 80),Z2401,Z2401⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4888 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z5489,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,Z6598,Z2652,Z2652⟩,⟨Z3799,(R (R Z7766 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4178 u20 20) u84 84),Z88,Z88⟩,⟨(R u7 Z1132 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),Z5755,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2953 121),Z7050,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4462,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨Z2222,(R Z5990 u28 28),Z2222,Z2222⟩,⟨Z3376,(R Z7322 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z599,(R (R Z4783 u76 76) u127 127),Z599,Z599⟩,⟨Z1614,(R Z5373 u90 90),Z1614,Z1614⟩,⟨Z2459,Z6358,Z2459,Z2459⟩,⟨Z3642,Z7627,Z3642,Z3642⟩⟩,⟨⟨Z882,(R (R (R Z5069 u20 20) u84 84) u117 117),Z882,Z882⟩,⟨(R u100 Z1862 100),Z5532,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6670,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3837,Z7829,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R Z5092 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5604 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2830,(R Z6762 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5185 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z5788 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),Z7167,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4618 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5305,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2246,Z6086,Z2246,Z2246⟩,⟨Z3443,(R Z7475 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z4829 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5405 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z6442 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,Z7712,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4039 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R Z5112 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R Z5639 u117 117),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6874,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4310 u90 90) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1231 u84 84),(R Z5205 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5848 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7224,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z496,Z4723,Z496,Z496⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5325 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2279 100),Z6182,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3506,Z7534,Z3506,Z3506⟩⟩,⟨⟨Z765,(R Z4866 u76 76),Z765,Z765⟩,⟨(R u100 Z1751 100),Z5434,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2610 u116 116),(R Z6538 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3759,(R Z7751 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4152 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5143 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4407 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨Z2196,(R Z5867 u127 127),Z2196,Z2196⟩,⟨Z3335,Z7274,Z3335,Z3335⟩⟩,⟨⟨Z547,(R (R (R Z4765 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨Z1582,(R Z5347 u90 90),Z1582,Z1582⟩,⟨(R Z2422 u45 45),(R (R Z6310 u28 28) u80 80),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3574,(R Z7592 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),(R Z5502 u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,Z6618,Z2658,Z2658⟩,⟨Z3806,Z7783,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5162 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),(R Z5760 u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2961 121),(R Z7079 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4547,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R Z5267 u127 127),Z1379,Z1379⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨Z3384,(R Z7358 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4788 u76 76) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5379 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6374,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,(R Z7647 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z897,(R (R (R Z5073 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5547 u117 117),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6690,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,Z7834,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3994 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z5097 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,Z5610,Z1954,Z1954⟩,⟨Z2836,(R (R Z6791 u80 80) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5190 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2112 121),(R Z5803 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z7195 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,(R (R Z5309 u117 117) u127 127),Z1458,Z1458⟩,⟨Z2254,Z6102,Z2254,Z2254⟩,⟨Z3470,(R (R Z7484 u80 80) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R Z4835 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5409 u90 90),Z1729,Z1729⟩,⟨Z2560,Z6466,Z2560,Z2560⟩,⟨Z3716,Z7723,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4121 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5117 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5644,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6910,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z306 7),Z4334,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z5211,Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5853 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7241,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z514,(R (R (R Z4751 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨Z1553,(R Z5330 u90 90),Z1553,Z1553⟩,⟨(R Z2291 u76 76),Z6214,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3522,Z7548,Z3522,Z3522⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4872 u76 76) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1755,(R Z5442 u127 127),Z1755,Z1755⟩,⟨Z2619,(R Z6554 u28 28),Z2619,Z2619⟩,⟨Z3775,(R Z7755 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4161 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5743 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7018,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4418 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),Z5238,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,(R Z5872 u127 127),Z2210,Z2210⟩,⟨Z3352,Z7279,Z3352,Z3352⟩⟩,⟨⟨Z553,(R Z4770 u76 76),Z553,Z553⟩,⟨Z1591,(R (R Z5351 u90 90) u127 127),Z1591,Z1591⟩,⟨(R u109 Z2428 109),(R Z6326 u80 80),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3610,(R Z7596 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5058 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),(R Z5508 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2663 u116 116),Z6634,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3825,(R Z7810 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4215,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2068 100),Z5771,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4563,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨Z2233,(R Z6022 u116 116),Z2233,Z2233⟩,⟨Z3390,Z7388,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4793 u76 76) u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),(R Z5384 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6390,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3665,Z7667,Z3665,Z3665⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z5552,Z1894,Z1894⟩,⟨(R u126 Z2809 126),(R Z6710 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3863,Z7845,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R (R Z5102 u20 20) u84 84),Z1034,Z1034⟩,⟨Z1962,Z5615,Z1962,Z1962⟩,⟨Z2848,(R Z6839 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R Z269 u14 14),(R Z4288 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1212,(R Z5195 u90 90),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5812 u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3071,(R (R Z7200 u80 80) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4681,Z440,Z440⟩,⟨Z1487,(R Z5314 u90 90),Z1487,Z1487⟩,⟨(R Z2264 u36 36),(R Z6130 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3489,(R Z7502 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R Z4850 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1736 u36 36),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6502,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3729,(R Z7737 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4130 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5122 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5652 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6955,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4366 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z5220,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u110 110),(R Z5858 u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7253 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R (R Z4755 u20 20) u76 76) u84 84),Z531,Z531⟩,⟨Z1560,(R Z5335 u90 90),Z1560,Z1560⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6246,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R Z4883 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),(R Z5472 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z6574,Z2632,Z2632⟩,⟨Z3782,(R Z7762 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4170 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R (R Z5152 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,(R Z5748 u117 117),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7038 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,Z4448,Z334,Z334⟩,⟨Z1370,(R Z5243 u117 117),Z1370,Z1370⟩,⟨Z2217,(R Z5970 u80 80),Z2217,Z2217⟩,⟨Z3359,Z7286,Z3359,Z3359⟩⟩,⟨⟨Z561,(R Z4775 u76 76),Z561,Z561⟩,⟨(R Z1604 u127 127),(R (R Z5369 u90 90) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2438 109),(R (R Z6342 u80 80) u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3632,Z7615,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5064 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),Z5515,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2668,Z6650,Z2668,Z2668⟩,⟨Z3829,Z7822,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4228,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1163 71),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z5779 u117 117),Z2072,Z2072⟩,⟨(R u57 Z3019 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4586 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨Z3422,(R Z7418 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1692 65),(R (R Z5389 u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6406,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3677,Z7674,Z3677,Z3677⟩⟩,⟨⟨Z917,(R (R (R Z5083 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨(R u109 Z1908 109),Z5570,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2816 126),Z6744,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5088 u20 20) u84 84),Z943,Z943⟩,⟨Z1931,(R Z5577 u117 117),Z1931,Z1931⟩,⟨Z2827,Z6757,Z2827,Z2827⟩⟩,⟨⟨Z194,Z4247,Z194,Z194⟩,⟨(R u71 Z1172 71),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,(R (R Z5785 u117 117) u127 127),Z2080,Z2080⟩,⟨(R u57 Z3030 57),Z7159,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4611,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5302 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3434,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4819 u76 76),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5401 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),Z6426,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3696,(R Z7693 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4035 u76 76) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R (R Z5109 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1974 u110 110),Z5622,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2874 u117 117),(R Z6847 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4306 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1228,(R Z5202 u90 90),Z1228,Z1228⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,⟨Z3107,(R Z7217 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z484 78),(R Z4715 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5321 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),(R Z6162 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3501,(R Z7524 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z4862 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5425,Z1746,Z1746⟩,⟨Z2605,Z6522,Z2605,Z2605⟩,⟨Z3756,(R Z7748 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4145 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5138 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5715,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6988,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4399,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1293 30),Z5228,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2189,(R Z5864 u117 117),Z2189,Z2189⟩,⟨Z3326,Z7268,Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1579,(R Z5343 u90 90),Z1579,Z1579⟩,⟨Z2407,(R Z6298 u80 80),Z2407,Z2407⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4890 u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1794 100),(R Z5493 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,Z6602,Z2655,Z2655⟩,⟨Z3801,(R (R Z7768 u28 28) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5158 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u36 36),(R Z5757 u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2955 121),(R Z7051 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4463,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z5259,Z1376,Z1376⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨Z3378,Z7327,Z3378,Z3378⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4784 u76 76) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1637,(R Z5375 u90 90),Z1637,Z1637⟩,⟨Z2461,(R Z6362 u28 28),Z2461,Z2461⟩,⟨Z3644,Z7636,Z3644,Z3644⟩⟩,⟨⟨Z884,(R (R Z5070 u20 20) u84 84),Z884,Z884⟩,⟨(R (R u100 Z1865 100) u116 116),Z5536,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6674,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3840,(R Z7830 u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3986 u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z5093 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5605,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2832,(R (R Z6783 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4253 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1197,Z1197⟩,⟨(R u57 Z2093 57),Z5796,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z7168 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4651,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5306 u127 127),Z1447,Z1447⟩,⟨Z2248,Z6090,Z2248,Z2248⟩,⟨Z3445,(R Z7479 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R Z4831 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5406 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z7714,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),(R (R Z5113 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),Z5640,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6878,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4311 u90 90) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1232,(R Z5206 u90 90),Z1232,Z1232⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5849 u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z7231,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z497,(R Z4730 u127 127),Z497,Z497⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5326 u90 90) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2280,Z6190,Z2280,Z2280⟩,⟨Z3517,Z7541,Z3517,Z3517⟩⟩,⟨⟨Z776,(R (R Z4867 u76 76) u127 127),Z776,Z776⟩,⟨(R u100 Z1752 100),Z5437,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2611,(R Z6542 u28 28),Z2611,Z2611⟩,⟨Z3760,(R (R Z7752 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4153 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z5736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7009,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4410,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5234 u127 127),Z1358,Z1358⟩,⟨Z2198,(R Z5868 u127 127),Z2198,Z2198⟩,⟨Z3337,Z7275,Z3337,Z3337⟩⟩,⟨⟨Z548,(R (R (R Z4766 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨Z1584,(R (R Z5348 u90 90) u117 117),Z1584,Z1584⟩,⟨(R Z2423 u45 45),(R Z6314 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3575,(R Z7593 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4901 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5504 u117 117),Z1805,Z1805⟩,⟨(R Z2660 u116 116),(R Z6622 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3808,Z7787,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5163 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2062 100),Z5768,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2962 121),(R (R Z7080 u80 80) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4554,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z5268,Z1381,Z1381⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨Z3385,Z7372,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4789 u76 76) u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5380 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6378,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,(R Z7648 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z909,(R (R (R Z5074 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R (R u100 Z1870 100) u116 116),Z5548,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6694 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3860,Z7837,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3997 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R (R Z5099 u20 20) u84 84),Z969,Z969⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨Z2838,(R Z6796 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4278 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1206,Z1206⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5804,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3058 121),(R Z7197 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4667,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z5310,Z1461,Z1461⟩,⟨Z2255,(R Z6110 u80 80),Z2255,Z2255⟩,⟨Z3471,(R (R Z7486 u80 80) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z4836 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,(R (R Z5411 u90 90) u127 127),Z1731,Z1731⟩,⟨Z2564,(R Z6486 u116 116),Z2564,Z2564⟩,⟨Z3722,(R Z7733 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4123 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5118 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5648 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z6912,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z314 7),Z4350,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z5215,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z5854,Z2164,Z2164⟩,⟨Z3231,Z7243,Z3231,Z3231⟩⟩,⟨⟨Z515,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z515,Z515⟩,⟨Z1554,(R Z5331 u90 90),Z1554,Z1554⟩,⟨(R u109 Z2332 109),Z6218,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3524,Z7553,Z3524,Z3524⟩⟩,⟨⟨(R Z782 u14 14),(R Z4873 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1758,(R Z5460 u117 117),Z1758,Z1758⟩,⟨Z2620,(R Z6558 u28 28),Z2620,Z2620⟩,⟨Z3776,(R (R Z7757 u28 28) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4162 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R Z5148 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2024,Z5744,Z2024,Z2024⟩,⟨(R u57 Z2945 57),Z7021,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),Z5240,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩,⟨⟨Z555,(R Z4771 u76 76),Z555,Z555⟩,⟨(R Z1601 u127 127),(R Z5363 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2429 109),(R Z6330 u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3611,Z7601,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5059 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1848 100),Z5510,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2664 u116 116),Z6638,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3826,Z7818,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,Z4219,Z141,Z141⟩,⟨(R u7 Z1149 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),Z5772,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7102,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4575 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,(R Z5281 u117 117),Z1389,Z1389⟩,⟨Z2234,Z6026,Z2234,Z2234⟩,⟨Z3413,(R (R Z7401 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R (R Z4794 u76 76) u90 90),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u1 Z1666 1),(R (R Z5386 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6394 u116 116),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3668,Z7668,Z3668,Z3668⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5079 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u45 45),Z5553,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2812 126),Z6731,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3866,(R Z7846 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5104 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1963,(R Z5616 u127 127),Z1963,Z1963⟩,⟨Z2857,(R Z6841 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z270,(R Z4291 u90 90),Z270,Z270⟩,⟨Z1217,(R Z5197 u90 90),Z1217,Z1217⟩,⟨(R u121 Z2123 121),(R (R Z5813 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7205 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z456,Z4683,Z456,Z456⟩,⟨Z1490,(R Z5316 u90 90),Z1490,Z1490⟩,⟨(R Z2266 u36 36),Z6134,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3491,Z7507,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R Z4852 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1738 u36 36),(R Z5415 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6506,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3750,(R Z7738 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4134 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1084 30),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1996 7),Z5708,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2907,(R Z6961 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z318 71),Z4370,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5221 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u110 110),(R (R Z5859 u117 117) u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3317,(R Z7254 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z535,(R (R (R Z4757 u20 20) u76 76) u84 84),Z535,Z535⟩,⟨Z1566,(R Z5337 u90 90),Z1566,Z1566⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6254 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3548,Z7571,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),(R Z4884 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),Z5474,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2634,Z6586,Z2634,Z2634⟩,⟨Z3783,(R Z7763 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4172 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2045,(R (R Z5749 u117 117) u127 127),Z2045,Z2045⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4450,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z5244,Z1372,Z1372⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨Z3372,Z7287,Z3372,Z3372⟩⟩,⟨⟨Z564,(R Z4777 u76 76),Z564,Z564⟩,⟨(R Z1605 u127 127),(R Z5370 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2440 109),(R Z6346 u80 80),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3633,Z7618,Z3633,Z3633⟩⟩,⟨⟨Z859,(R (R Z5066 u20 20) u84 84),Z859,Z859⟩,⟨(R u100 Z1855 100),(R Z5517 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2671,Z6654,Z2671,Z2671⟩,⟨Z3830,Z7823,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4231,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u71 Z1165 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2073 100),Z5780,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3020 57),Z7148,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4587 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1393,(R Z5294 u117 117),Z1393,Z1393⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨Z3424,(R (R Z7444 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z683 78),(R Z4800 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),(R Z5397 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6410 u28 28),Z2507,Z2507⟩,⟨Z3689,Z7678,Z3689,Z3689⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5573 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),Z6745,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31554 ok31554)
