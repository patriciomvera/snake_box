import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s20398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749694074175532) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1103489672254357546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 121510599237781) (lf 3260687)) (node (node (lf 1155211) (lf 1117015860944044084) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 7453340366678639755276) (lf 132503030833297) (lf 132503030833297)) (lf 14832853205) (lf 3211609)) (node (node (lf 14161207443) (lf 14227947604) (lf 14161207443) (lf 14161207443)) (lf 106115624272048) (lf 13208400238163494748198) (lf 9328607284)) (node (node (lf 121506572230797) (lf 1103475376589717516) (lf 121506572230797) (lf 121506572230797)) (lf 42336231399437) (lf 1728691) (lf 954848888547131420))) (node (node (node (lf 1204359) (lf 8486457131592242069548) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 1103512763743715396) (lf 783720904639398026) (lf 783720904639398026)) (lf 119311441748167) (lf 3211553)) (node (node (lf 6346382602072256233604) (lf 8486466144289054965814) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 828753600833699860) (lf 1499191) (lf 1499191)) (lf 15101321435) (lf 3457381)) (node (node (lf 10256777031044682629126) (lf 136354475212896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 15235342531) (lf 16712081637) (lf 105562444922938)) (node (node (lf 10671579287) (lf 1103489670777962516) (lf 10671579287) (lf 10671579287)) (lf 647243) (lf 2023655) (lf 131951865233436))) (node (node (node (lf 4630618117) (lf 125351036928052) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907620) (lf 1071957875511640072) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9076798001593970114710) (lf 3522869)) (node (node (lf 1433759) (lf 954875276826345530) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 118759604551712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510288929) (lf 3359091)) (node (node (lf 14563860617) (lf 9150593983432754987092) (lf 14563860617) (lf 14563860617)) (lf 1026937276964839618) (lf 15906480301) (lf 981896878281670732)) (node (node (lf 6644080675) (lf 1103472078994309146) (lf 6644080675) (lf 6644080675)) (lf 7584096333) (lf 16376496348) (lf 3892740136))) (node (node (node (lf 1122439) (lf 16643981364) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 7453178237092054122508) (lf 16040468655) (lf 16040468655)) (lf 16711885013) (lf 3162443)) (node (node (lf 11879456909) (lf 125357211287616) (lf 11879456909) (lf 11879456909)) (node (lf 532509) (lf 909828290939273254) (lf 532509) (lf 532509)) (lf 15504007331) (lf 85771235524636)) (node (node (lf 85232590957989897477251082) (lf 1103473177297993736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1035945575865442438) (lf 202317723713584) (lf 864776894657495068)) (node (node (lf 55528894308389) (lf 134706147213344) (lf 55528894308389) (lf 55528894308389)) (lf 14430134467) (lf 3547567) (lf 1008922871206674472)))) (node (node (node (node (lf 548869) (lf 981879282807029804) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 134702926594110) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9003002018649834406036) (lf 3277077)) (node (node (lf 1155085) (lf 954863182198292534) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 6272586620770541846548) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101305037) (lf 3391835)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 12953518256) (lf 16577847527) (lf 112159514787892)) (node (node (lf 120956816408716) (lf 1103492968776024076) (lf 120956816408716) (lf 120956816408716)) (lf 112713566560397) (lf 2007253) (lf 1026906483658801180))) (node (node (node (lf 1597579) (lf 918834384642424884) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 630578716770140168) (lf 1417261) (lf 1417261)) (lf 119311441649815) (lf 3195173)) (node (node (lf 647185) (lf 954868679756480570) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 972878684648833046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101321375) (lf 3457383)) (node (node (lf 12282159251) (lf 15435907174) (lf 12282159251) (lf 12282159251)) (lf 1613893) (lf 16644882660) (lf 119856096297018)) (node (node (lf 14966579351) (lf 1103466581167652886) (lf 14966579351) (lf 14966579351)) (lf 5302214727) (lf 16577781943) (lf 8412670146501176623132))) (node (node (node (lf 11074084997) (lf 12885426228) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 828743704692031500) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3547567)) (node (node (lf 1187857) (lf 1080980466318344250) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 7969759141945038684196) (lf 16711622839) (lf 16711622839)) (lf 15101313244) (lf 3252619)) (node (node (lf 14564139157) (lf 9150621006130030886998) (lf 14564139157) (lf 14564139157)) (lf 8412670172895966150788) (lf 62129856929839) (lf 1080990363735162982)) (node (node (lf 12013838499) (lf 1103486372645683226) (lf 12013838499) (lf 12013838499)) (lf 1513271053890732048) (lf 16510730462) (lf 117653515960360))) (node (node (node (lf 1122313) (lf 1026932871938015284) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 101164465258508) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3178833)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 7453367402570055188518) (lf 1564735) (lf 1564735)) (lf 195719848296484) (lf 918820095219302428)) (node (node (lf 981871590655615114) (lf 1103489669972656136) (lf 981871590655615114) (lf 981871590655615114)) (lf 99739700883462732043010058) (lf 974931) (lf 963856087936040988)) (node (node (lf 125905692565637) (lf 1103489671851704356) (lf 125905692565637) (lf 125905692565637)) (lf 8043744303020015894674) (lf 3260681) (lf 1026943867054456872)))) (node (node (node (node (lf 548883) (lf 94565114003500) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 134704671424600) (lf 22542605918217) (lf 22542605918217)) (lf 1761367) (lf 3277079)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (node (lf 3557187619) (lf 7453178241490100633620) (lf 3557187619) (lf 3557187619)) (lf 14832738461) (lf 3244383)) (node (node (lf 10182981046450943836164) (lf 136353804124246) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 5033746499) (lf 15503777959) (lf 126453166161972)) (node (node (lf 2214846487) (lf 1103464382010146836) (lf 2214846487) (lf 2214846487)) (lf 130305886822541) (lf 8121147447) (lf 1116978477548388380))) (node (node (node (lf 7158066364012550996100) (lf 1080963973643681844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 828752500516749320) (lf 26941055082509) (lf 26941055082509)) (lf 135804653068487) (lf 3309863)) (node (node (lf 1187979) (lf 14362001466) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 101165404782618) (lf 101717107859607) (lf 101717107859607)) (lf 14967070879) (lf 3441003)) (node (node (lf 14429905047) (lf 8043744298613848326220) (lf 14429905047) (lf 14429905047)) (lf 11953940565910645915652) (lf 1630363545429098570) (lf 12885426187)) (node (node (lf 10625612834976808796176) (lf 1103475377260806166) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7449731143) (lf 25233924214) (lf 9150548916650155622428))) (node (node (node (lf 13221601413) (lf 14227767348) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 7453151215494289850380) (lf 3154468903) (lf 3154468903)) (lf 1549304248956297300) (lf 3260741)) (node (node (lf 139277) (lf 1026943867054456890) (lf 139277) (lf 139277)) (node (lf 3959775259) (lf 1071957877390688292) (lf 3959775259) (lf 3959775259)) (lf 6913040483) (lf 3449251)) (node (node (lf 118759605059732) (lf 9150612004428334268512) (lf 118759605059732) (lf 118759605059732)) (lf 12027736546106338197510) (lf 16175194343) (lf 774704900767809564)) (node (node (lf 15235080355) (lf 134701583253536) (lf 15235080355) (lf 15235080355)) (lf 6107603027) (lf 3162371) (lf 112155286781992))) (node (node (node (lf 1188972292462395396) (lf 1008922871206674484) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446959) (lf 7969732107153134878732) (lf 62126769446959) (lf 62126769446959)) (lf 122610379350227) (lf 3293521)) (node (node (lf 1812127763) (lf 116561923440716) (lf 1812127763) (lf 1812127763)) (node (lf 12953575599) (lf 909834889216999492) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 94567328481320)) (node (node (lf 18143888236557) (lf 1103503963624030216) (lf 18143888236557) (lf 18143888236557)) (lf 8043708269824413548682) (lf 2007267) (lf 85769020932124)) (node (node (lf 125355399856260) (lf 1103503965503078436) (lf 125355399856260) (lf 125355399856260)) (lf 1531272257522516036) (lf 3195149) (lf 94561892728876)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 1103512763341062206) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 47834326425623) (lf 3244315)) (node (node (lf 112711552868493) (lf 12214681654) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 101165002129428) (lf 12282388627) (lf 12282388627)) (lf 12913153249393756520526) (lf 3514795)) (node (node (lf 14295408773) (lf 14630600794) (lf 14295408773) (lf 14295408773)) (lf 14161584323) (lf 9076870067985174806694) (lf 100064886734902)) (node (node (lf 4228112411) (lf 1103473178103300116) (lf 4228112411) (lf 4228112411)) (lf 1062970472097464460) (lf 2040055) (lf 119857237147676))) (node (node (node (lf 2483101701) (lf 116553870164020) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 828759097586614280) (lf 97318390243469) (lf 97318390243469)) (lf 8191327264458147414166) (lf 3195179)) (node (node (lf 1695889) (lf 15435874362) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 828753601236353050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3309935)) (node (node (lf 10134659209) (lf 8265105231896812109908) (lf 10134659209) (lf 10134659209)) (lf 125908377247941) (lf 16175177933) (lf 14630871130)) (node (node (lf 10625756967207516209168) (lf 1103490770423824406) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 14966972615) (lf 1121531563521802424) (lf 94561490010152))) (node (node (node (lf 73735) (lf 15301640244) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 6272586616372495335436) (lf 7449468967) (lf 7449468967)) (lf 136904298930391) (lf 3227975)) (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (node (lf 483373) (lf 7969786164642314584102) (lf 483373) (lf 483373)) (lf 15504023779) (lf 3187075)) (node (node (lf 1269787) (lf 1103464381204840456) (lf 1269787) (lf 1269787)) (lf 127008023109831) (lf 16040911023) (lf 774704901707366428)) (node (node (lf 1351717) (lf 134703328296992) (lf 1351717) (lf 1351717)) (lf 14698586323) (lf 3318163) (lf 14630469672))) (node (node (node (lf 106507) (lf 1008923970718318644) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 7969786150348663422988) (lf 132503030849709) (lf 132503030849709)) (lf 999920078253867210) (lf 3473749)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 864796144030826654) (lf 61029808365639) (lf 94567328546860)) (node (node (lf 2214830101) (lf 1103466580496564236) (lf 2214830101) (lf 2214830101)) (lf 981897982089117834) (lf 2023635) (lf 8486322014807327686684)) (node (node (lf 56628540153895) (lf 1103489671985922086) (lf 56628540153895) (lf 56628540153895)) (lf 119311307530437) (lf 3326221) (lf 981879282806980652))))) (node (node (node (node (node (lf 90117) (lf 11543199788) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1103500667370799146) (lf 127005875298467) (lf 127005875298467)) (lf 119311307415701) (lf 3326223)) (node (node (lf 1269899) (lf 1117019159478976564) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 5682272796012252938260) (lf 132504104607889) (lf 132504104607889)) (lf 14832853197) (lf 3227993)) (node (node (lf 12013756563) (lf 131955623329876) (lf 12013756563) (lf 12013756563)) (lf 106115624272048) (lf 16040911075) (lf 105562444922932)) (node (node (lf 121506572181645) (lf 134702523580428) (lf 121506572181645) (lf 121506572181645)) (lf 5167947789) (lf 1108019663920054450) (lf 963856087936090140))) (node (node (node (lf 1335431) (lf 8412724198492798189612) (lf 1335431) (lf 1335431)) (node (lf 95669055742090) (lf 1103512763877933126) (lf 95669055742090) (lf 95669055742090)) (lf 122610110881991) (lf 3244321)) (node (node (lf 7526974222789667537028) (lf 9150548930943806783542) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 7453367392674450538516) (lf 34638307581975) (lf 34638307581975)) (lf 15101321431) (lf 3506533)) (node (node (lf 10256777044238822162438) (lf 126459138850916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 14161633475) (lf 136355549855972) (lf 1105978)) (node (node (lf 12819095707) (lf 1103492969312894996) (lf 12819095707) (lf 12819095707)) (lf 647239) (lf 2023639) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 7114014772) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 6051198665889813790732) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1777753) (lf 3359031)) (node (node (lf 1695903) (lf 1026932871938015290) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 828753601907441700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025212121) (lf 3391859)) (node (node (lf 14564139159) (lf 9150611997831264501844) (lf 14564139159) (lf 14564139159)) (lf 954875284410613892) (lf 1080994217999302828) (lf 1117004867103031372)) (node (node (lf 2886000675) (lf 1103473178505953306) (lf 2886000675) (lf 2886000675)) (lf 1513262256589733904) (lf 16577847487) (lf 426024))) (node (node (node (lf 1237127) (lf 954875276826345524) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 738667307118886924) (lf 11745452199) (lf 11745452199)) (lf 16711950553) (lf 3195211)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (node (lf 434221) (lf 972878685722574886) (lf 434221) (lf 434221)) (lf 1876069) (lf 819740903416971292)) (node (node (lf 120407194837147) (lf 1103475376321282056) (lf 120407194837147) (lf 120407194837147)) (lf 8486466157489704943750) (lf 16175194289) (lf 10469408796)) (node (node (lf 55528894341157) (lf 1103475378200330276) (lf 55528894341157) (lf 55528894341157)) (lf 14430134419) (lf 3178761) (lf 1117009263874179112)))) (node (node (node (node (lf 155655) (lf 1008900880973905964) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 134703329247300) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9002984002601856041108) (lf 3162391)) (node (node (lf 80999653353768227677749252) (lf 1008906378532044854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 828747003763834900) (lf 1466419) (lf 1466419)) (lf 15101304989) (lf 3440987)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 1597507) (lf 16040911047) (lf 116557561364532)) (node (node (lf 120956816359564) (lf 1103500665357533196) (lf 120956816359564) (lf 120956816359564)) (lf 121509793849485) (lf 2023543) (lf 1035913683047759900))) (node (node (node (lf 1335443) (lf 954863182198259764) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 5682263782215928414216) (lf 26941055131685) (lf 26941055131685)) (lf 122609976631495) (lf 3162407)) (node (node (lf 385055) (lf 1116998268757737530) (lf 385055) (lf 385055)) (node (lf 105015777091763) (lf 738675003700281370) (lf 105015777091763) (lf 105015777091763)) (lf 122610245099727) (lf 3539303)) (node (node (lf 14429642899) (lf 16107044970) (lf 14429642899) (lf 14429642899)) (lf 55531042086981) (lf 16644964582) (lf 123154631229498)) (node (node (lf 14966841503) (lf 134700240994326) (lf 14966841503) (lf 14966841503)) (lf 6375989323) (lf 16577650871) (lf 8855392004271011168284))) (node (node (node (lf 13221568645) (lf 954868679756480564) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 7010429357724455305228) (lf 3288719403) (lf 3288719403)) (lf 66526963769429) (lf 3178821)) (node (node (lf 1140957193) (lf 1117009263874179130) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 828759099465662500) (lf 16711688377) (lf 16711688377)) (lf 15101313240) (lf 3375481)) (node (node (lf 14564139145) (lf 8486511200076538052698) (lf 14564139145) (lf 14564139145)) (lf 1026937276964839556) (lf 62129856897071) (lf 1117019160754192486)) (node (node (lf 15235063971) (lf 1103500666297057306) (lf 15235063971) (lf 15235063971)) (lf 1513271053890715664) (lf 16510730430) (lf 131948911951912))) (node (node (node (lf 9740061023700435124228) (lf 1035940071326974004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 855760899175350284) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275530) (lf 3211601)) (node (node (lf 1812111379) (lf 7896161332227578953792) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 828759099868315690) (lf 35738356211759) (lf 35738356211759)) (lf 15369789637) (lf 1026906486276390940)) (node (node (lf 981871590588432522) (lf 1103490769484300296) (lf 981871590588432522) (lf 981871590588432522)) (lf 99740291179273090748661770) (lf 811091) (lf 981870486713958428)) (node (node (lf 94569074278532) (lf 1103490771363348516) (lf 94569074278532) (lf 94569074278532)) (lf 1744981) (lf 3293449) (lf 123152416636968)))) (node (node (node (node (lf 548899) (lf 1080958476085575724) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 134705074077790) (lf 26940786663433) (lf 26940786663433)) (lf 52232775721031) (lf 3326231)) (node (node (lf 95117487743109) (lf 119858981978166) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959873587) (lf 738671705165398036) (lf 3959873587) (lf 3959873587)) (lf 8265136760400524181660) (lf 3277151)) (node (node (lf 10537312403) (lf 123159932829786) (lf 10537312403) (lf 10537312403)) (lf 5570617411) (lf 131407143526599) (lf 9329000500)) (node (node (lf 4228128799) (lf 1103466581033435156) (lf 4228128799) (lf 4228128799)) (lf 1062970472097464516) (lf 7986798679) (lf 105563585773596))) (node (node (node (lf 1089541) (lf 105557411708980) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 7969732104954111623176) (lf 97318390292645) (lf 97318390292645)) (lf 122609976533143) (lf 3408169)) (node (node (lf 1187975) (lf 14630469690) (lf 1187975) (lf 1187975)) (node (lf 105015642841255) (lf 855768595756744730) (lf 105015642841255) (lf 105015642841255)) (lf 14967038159) (lf 3457387)) (node (node (lf 118209782145171) (lf 8486484170782192386124) (lf 118209782145171) (lf 118209782145171)) (lf 117111747289283) (lf 1630363545429098538) (lf 13691347020)) (node (node (lf 10625756950164884652048) (lf 134702523662358) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 13893198023) (lf 206716307161176) (lf 8412724189696705167388))) (node (node (node (lf 11074183301) (lf 14362001460) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 5682272791614206427148) (lf 4228243499) (lf 4228243499)) (lf 123709622509781) (lf 3342661)) (node (node (lf 2214731785) (lf 1080989262411497530) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 828755801064947750) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 3473785)) (node (node (lf 972878684649324680) (lf 1080989262411546724) (lf 972878684649324680) (lf 972878684649324680)) (lf 12027736550504384708614) (lf 16175194319) (lf 85765396955164)) (node (node (lf 12013887651) (lf 134701985955872) (lf 12013887651) (lf 12013887651)) (lf 6107619411) (lf 3187075) (lf 123151745237032))) (node (node (node (lf 1188972292932182022) (lf 1026937269984591924) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 62126769446953) (lf 828753600296828940) (lf 62126769446953) (lf 62126769446953)) (lf 122610379350219) (lf 3342673)) (node (node (lf 5570224147) (lf 119860458373196) (lf 5570224147) (lf 5570224147)) (lf 12953575583) (lf 15369543845) (lf 9328558120)) (node (node (lf 15944730714125) (lf 1103512759717183496) (lf 15944730714125) (lf 15944730714125)) (lf 927853687049044106) (lf 2007251) (lf 1080949679992504348)) (node (node (lf 1026915284114751620) (lf 1103512761596231716) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1531272257522515988) (lf 3244301) (lf 11543150636)))) (node (node (node (node (lf 1335429) (lf 11543593004) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1103490773510832196) (lf 1400875) (lf 1400875)) (lf 52232641372183) (lf 3277083)) (node (node (lf 95118293049477) (lf 136351656640566) (lf 95118293049477) (lf 95118293049477)) (node (lf 100067571941522) (lf 855765297221861396) (lf 100067571941522) (lf 100067571941522)) (lf 105784551419033653416149022) (lf 3375461)) (node (node (lf 954848892909928580) (lf 136354072559706) (lf 954848892909928580) (lf 954848892909928580)) (lf 15235326147) (lf 16175128805) (lf 1035927979182309430)) (node (node (lf 6375596059) (lf 1103475377126588436) (lf 6375596059) (lf 6375596059)) (lf 8707854107422429315212) (lf 16712130791) (lf 123155772080156))) (node (node (node (lf 4630585349) (lf 117653516009524) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 7969786148149640167432) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002144061571222) (lf 3309867)) (node (node (lf 1302667) (lf 868410) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 972878684917268506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338137) (lf 3441009)) (node (node (lf 12416376981) (lf 8412679184486756958292) (lf 12416376981) (lf 12416376981)) (lf 117111747289221) (lf 16175177901) (lf 15033171975)) (node (node (lf 1335331) (lf 1103500666028621846) (lf 1335331) (lf 1335331)) (lf 16040714439) (lf 2007277) (lf 94561892663336))) (node (node (node (lf 188423) (lf 15435874356) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 828747003226963980) (lf 7449600047) (lf 7449600047)) (lf 15101272279) (lf 3260743)) (node (node (lf 270353) (lf 117660629778496) (lf 270353) (lf 270353)) (node (lf 483357) (lf 855785095410728998) (lf 483357) (lf 483357)) (lf 15369789635) (lf 3219847)) (node (node (lf 50031738724379) (lf 1103466580228128776) (lf 50031738724379) (lf 50031738724379)) (lf 963883583311200390) (lf 1080995317645164718) (lf 94568469331996)) (node (node (lf 55528894275619) (lf 134703730999328) (lf 55528894275619) (lf 55528894275619)) (lf 14295916739) (lf 3350935) (lf 868392))) (node (node (node (lf 221195) (lf 1035945568885194804) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 882806691430170636) (lf 132504104607919) (lf 132504104607919)) (lf 999920078253867162) (lf 3490133)) (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (lf 1581121) (lf 65428391780423) (lf 94567328596012)) (node (node (lf 2214830093) (lf 134699569905676) (lf 2214830093) (lf 2214830093)) (lf 1679437) (lf 2023603) (lf 864776894657544220)) (node (node (lf 88858040197222780681601030) (lf 1103500667102363686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 121510330785989) (lf 3162383) (lf 1008900880973856812))))) (node (node (node (node (node (lf 155653) (lf 918828887084318764) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1103512761998884906) (lf 127005875364007) (lf 127005875364007)) (lf 121510330671253) (lf 3195157)) (node (node (lf 1400971) (lf 12214288438) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 6051225691885624573972) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832853149) (lf 3277145)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (lf 12953567416) (lf 15504007367) (lf 1105972)) (node (node (lf 86321998758028) (lf 1103489670241091596) (lf 86321998758028) (lf 86321998758028)) (lf 1495237412451287052) (lf 2040053) (lf 981870486714007580))) (node (node (node (lf 1204363) (lf 100059450884148) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 5460866824533992112136) (lf 94569476931722) (lf 94569476931722)) (lf 122610110881943) (lf 3277089)) (node (node (lf 7527046280383705464964) (lf 9150620988537844842550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 693636808134836246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025162911) (lf 3359079)) (node (node (lf 10256777044239291965446) (lf 15301689444) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 15235375299) (lf 136355549855972) (lf 1138746)) (node (node (lf 14966579355) (lf 1103500665894404116) (lf 14966579355) (lf 14966579355)) (lf 778319) (lf 2023607) (lf 7896161312436369653788))) (node (node (node (lf 9463472261) (lf 131948912001076) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 6124985642184786214924) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348821) (lf 3522871)) (node (node (lf 1695919) (lf 1035944469373550650) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 7969741127546529169444) (lf 12953526455) (lf 12953526455)) (lf 123709958095064) (lf 3424627)) (node (node (lf 12416360585) (lf 8412724221582542372950) (lf 12416360585) (lf 12416360585)) (lf 1026932878448541828) (lf 1957999) (lf 1008922874092453972)) (node (node (lf 11208532131) (lf 1103475377529241626) (lf 11208532131) (lf 11208532131)) (lf 1513271052682756112) (lf 16577716415) (lf 112155286732840))) (node (node (node (lf 1368199) (lf 981896874993221684) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 747674506507845644) (lf 12819226795) (lf 12819226795)) (lf 1117015867454570708) (lf 3244363)) (node (node (lf 96766755176584) (lf 12885770304) (lf 96766755176584) (lf 96766755176584)) (node (lf 434205) (lf 999900283486847014) (lf 434205) (lf 434205)) (lf 195719848542276) (lf 85771235573788)) (node (node (lf 711654513434574986) (lf 134702523547656) (lf 711654513434574986) (lf 711654513434574986)) (lf 1663051) (lf 132507124990128) (lf 918820090991247388)) (node (node (lf 88253503491431971867082756) (lf 134702523777060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14698569923) (lf 3211529) (lf 1008923970718318632)))) (node (node (node (node (lf 155659) (lf 1026915279751823404) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 134703463465030) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9003002017000365523092) (lf 3211543)) (node (node (lf 81000833945388945089052676) (lf 1080963973643714614) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 7010456383720266088468) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 3473755)) (node (node (lf 46732801122309) (lf 14362165334) (lf 46732801122309) (lf 46732801122309)) (lf 4765294659) (lf 16040911015) (lf 119856096297012)) (node (node (lf 1302559) (lf 1103503963892465676) (lf 1302559) (lf 1302559)) (lf 130305886871693) (lf 8121147495) (lf 85769020981276))) (node (node (node (lf 1597587) (lf 963870381587218484) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 666607513789169672) (lf 26941055131661) (lf 26941055131661)) (lf 122609976631447) (lf 3227943)) (node (node (lf 647199) (lf 13690830906) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 747682203089240090) (lf 105015777091751) (lf 105015777091751)) (lf 14967070935) (lf 3359083)) (node (node (lf 12282224791) (lf 16643981418) (lf 12282224791) (lf 12282224791)) (lf 11953868503918561476612) (lf 16644964580) (lf 136348770959418)) (node (node (lf 999903581552459926) (lf 1103472078725873686) (lf 999903581552459926) (lf 999903581552459926)) (lf 7449731147) (lf 2039929) (lf 9150539909450900865052))) (node (node (node (lf 10000375941) (lf 1116998268757737524) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 7231790286609372577804) (lf 4228259887) (lf 4228259887)) (lf 1549291054346977364) (lf 3195205)) (node (node (lf 2214731789) (lf 1035945568885194810) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 7969786163542802956324) (lf 136352328261814) (lf 136352328261814)) (lf 15101296856) (lf 3408249)) (node (node (lf 101165137297544) (lf 1008926170412744794) (lf 101165137297544) (lf 101165137297544)) (lf 1630279) (lf 13503521126143666995278) (lf 131950724382826)) (node (node (lf 11476983971) (lf 134701180551200) (lf 11476983971) (lf 11476983971)) (lf 1728595) (lf 16510599358) (lf 136347495333928))) (node (node (node (lf 1188959098322862084) (lf 1080976068271767604) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040583343) (lf 891789696731185164) (lf 16040583343) (lf 16040583343)) (lf 1558297154224275482) (lf 3244369)) (node (node (lf 3422724115) (lf 8265105220901695832128) (lf 3422724115) (lf 3422724115)) (node (lf 34638576148527) (lf 7969786166841337839658) (lf 34638576148527) (lf 34638576148527)) (lf 15369789605) (lf 85771235967004)) (node (node (lf 1286173) (lf 1103492968507588616) (lf 1286173) (lf 1286173)) (lf 99740291233317385855918090) (lf 1666396739890462770) (lf 1008892084880834588)) (node (node (lf 125355869642914) (lf 1103492970386636836) (lf 125355869642914) (lf 125355869642914)) (lf 46734814781461) (lf 3326217) (lf 1117015860944044072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564659515436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 134706147819630) (lf 26940786647049) (lf 26940786647049)) (lf 52232775720983) (lf 3162395)) (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405347) (lf 747678904554356756) (lf 3691405347) (lf 3691405347)) (lf 1826911) (lf 3318163)) (node (node (lf 14295408787) (lf 125358956118106) (lf 14295408787) (lf 14295408787)) (lf 13356277955) (lf 135805726941383) (lf 131950724382772)) (node (node (lf 6375612447) (lf 134700106776596) (lf 6375612447) (lf 6375612447)) (lf 990904631520952460) (lf 7986798647) (lf 112160655638556))) (node (node (node (lf 872488965) (lf 475188) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 828753600028393480) (lf 97318390292621) (lf 97318390292621)) (lf 135804653068439) (lf 3457321)) (node (node (lf 1302673) (lf 15033172026) (lf 1302673) (lf 1302673)) (node (lf 105015642841239) (lf 891797393312579610) (lf 105015642841239) (lf 105015642841239)) (lf 14967038111) (lf 3162479)) (node (node (lf 118209782210711) (lf 981896876067078220) (lf 118209782210711) (lf 118209782210711)) (lf 125907840311491) (lf 1630361895557480490) (lf 14228217940)) (node (node (lf 87046201075363972919820304) (lf 1103486372377247766) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14966972619) (lf 25233924184) (lf 9150593952646429409308))) (node (node (node (lf 13221666949) (lf 14630469684) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 6051225687487578062860) (lf 7449468971) (lf 7449468971)) (lf 136903762043093) (lf 3162439)) (node (node (lf 3288473609) (lf 1117019159478976570) (lf 3288473609) (lf 3288473609)) (node (lf 532539) (lf 7231889380094826070054) (lf 532539) (lf 532539)) (lf 7181492323) (lf 3506553)) (node (node (lf 118759605059720) (lf 1103458883646619656) (lf 118759605059720) (lf 118759605059720)) (lf 12027736550504854511622) (lf 16175194287) (lf 85765799608348)) (node (node (lf 15235113123) (lf 16443179040) (lf 15235113123) (lf 15235113123)) (lf 5839151123) (lf 3195139) (lf 131948912001064))) (node (node (node (lf 9731907717) (lf 1080980466318344244) (lf 9731907717) (lf 9731907717)) (node (lf 91882494649641645491159056) (lf 828755799320117260) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 122610245066907) (lf 3375445)) (node (node (lf 10134659219) (lf 123158993305676) (lf 10134659219) (lf 10134659219)) (lf 12819292335) (lf 9003074083391570215076) (lf 131950724382760)) (node (node (lf 1946378261) (lf 1103463281961631756) (lf 1946378261) (lf 1946378261)) (lf 981897982156300426) (lf 2007219) (lf 1116978477548339228)) (node (node (lf 125355869642884) (lf 1103475378334548006) (lf 125355869642884) (lf 125355869642884)) (lf 1531270608053633044) (lf 3260685) (lf 918828887084269612)))) (node (node (node (node (lf 1597573) (lf 136350985551916) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1103500669115629636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 65426780905495) (lf 3326235)) (node (node (lf 112711552835717) (lf 8265096208204882935862) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557072917) (lf 891794094777696276) (lf 3557072917) (lf 3557072917)) (lf 12913153249393756454942) (lf 3391845)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 13624729795) (lf 16711999717) (lf 1080963975456096310)) (node (node (lf 4228112407) (lf 134702523645972) (lf 4228112407) (lf 4228112407)) (lf 1062970472097415308) (lf 16712130775) (lf 126454307012636))) (node (node (node (lf 1409392645) (lf 119852807700532) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 891813890416492552) (lf 130303739076749) (lf 130303739076749)) (lf 9076770979996205891734) (lf 3326251)) (node (node (lf 1433739) (lf 16107044922) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 7969903251635556663322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690018337) (lf 3457393)) (node (node (lf 14563860629) (lf 8412724220483030745172) (lf 14563860629) (lf 14563860629)) (lf 125907840311429) (lf 15906676941) (lf 1138794)) (node (node (lf 2617548835) (lf 1103512760656707606) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 2007261) (lf 954857684640038952))) (node (node (node (lf 319495) (lf 868404) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 7010456379322219577356) (lf 11879702699) (lf 11879702699)) (lf 16711885015) (lf 3293511)) (node (node (lf 401425) (lf 119859653066816) (lf 401425) (lf 401425)) (node (lf 532533) (lf 882806693175001126) (lf 532533) (lf 532533)) (lf 15369789603) (lf 3416479)) (node (node (lf 85231410240267290920763402) (lf 134699301470216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1035941177349128326) (lf 1974385) (lf 9150359765465805717532)) (node (node (lf 29140078370853) (lf 134704670638112) (lf 29140078370853) (lf 29140078370853)) (lf 14295916691) (lf 3482023) (lf 16643981352))) (node (node (node (lf 352267) (lf 1117010363385823284) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 909828289194442764) (lf 106114751766673) (lf 106114751766673)) (lf 999919527894007962) (lf 3490135)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 35738356162593) (lf 61029808136231) (lf 11543863340)) (node (node (lf 1946329101) (lf 1103472078054785036) (lf 1946329101) (lf 1946329101)) (lf 5167996997) (lf 1859795) (lf 10469457948)) (node (node (lf 88859811084653856798556166) (lf 1103512761730449446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117112149942421) (lf 3211535) (lf 1026915279751774252))))) (node (node (node (node (node (lf 286725) (lf 954857684640153644) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 1103489672657010736) (lf 819750800901554310) (lf 819750800901554310)) (lf 9003002018649834406084) (lf 3227925)) (node (node (lf 1663115) (lf 918834384642457654) (lf 1663115) (lf 1663115)) (node (lf 1080961229026328720) (lf 6125012668180596998164) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101305045) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953567408) (lf 15504007335) (lf 1138740)) (node (node (lf 120956816408724) (lf 1103490769752735756) (lf 120956816408724) (lf 120956816408724)) (lf 121509793849541) (lf 2007269) (lf 1008892084880883740))) (node (node (node (lf 1335435) (lf 12214255668) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 5682227753418909384712) (lf 95668988559498) (lf 95668988559498)) (lf 135804250415303) (lf 3326241)) (node (node (lf 253969) (lf 12885426234) (lf 253969) (lf 253969)) (node (lf 11437512784544503578646) (lf 828753600967917590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321423) (lf 3408231)) (node (node (lf 10671546515) (lf 136354743648356) (lf 10671546515) (lf 10671546515)) (lf 8338874188302428700867) (lf 16108011748) (lf 116557561364538)) (node (node (lf 12819095703) (lf 1103512760522489876) (lf 12819095703) (lf 12819095703)) (lf 909391) (lf 16577781975) (lf 8265096193911231774748))) (node (node (node (lf 10000343173) (lf 136347495383092) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 6272559594774731063308) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426882133) (lf 3350935)) (node (node (lf 7600842271574581133446) (lf 116555346772026) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 828755800930730020) (lf 136902151184567) (lf 136902151184567)) (lf 123709958095064) (lf 3506547)) (node (node (lf 14563844233) (lf 8855464093750886432854) (lf 14563844233) (lf 14563844233)) (lf 1026937276495052932) (lf 62129856929895) (lf 1117009265149542484)) (node (node (lf 11476967587) (lf 134702523695130) (lf 11476967587) (lf 11476967587)) (lf 12396716473472877428752) (lf 16040845503) (lf 116553870114856))) (node (node (node (lf 1630343) (lf 1008918473160097844) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 765688905285763084) (lf 16040452267) (lf 16040452267)) (lf 1794139) (lf 3391821)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (node (lf 368669) (lf 1071957877524906022) (lf 368669) (lf 368669)) (lf 195719848542244) (lf 10470121500)) (node (node (lf 8043492070650799079562) (lf 1103486371437723656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 58829979623499) (lf 974947) (lf 954848888547082268)) (node (node (lf 125905692565667) (lf 1103486373316771876) (lf 125905692565667) (lf 125905692565667)) (lf 14698569875) (lf 3227913) (lf 1008926169741606952)))) (node (node (node (node (lf 548875) (lf 1035922479140782124) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 134703731900490) (lf 26940786663461) (lf 26940786663461)) (lf 9003002018649834291348) (lf 3227927)) (node (node (lf 81000834017446539126980612) (lf 116560447045686) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 7305604288900155785236) (lf 3959857203) (lf 3959857203)) (lf 14832803997) (lf 3162463)) (node (node (lf 10182836931262867980292) (lf 131955757547606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 5033730115) (lf 16577781959) (lf 123154631229492)) (node (node (lf 2214846491) (lf 1103512759985618956) (lf 2214846491) (lf 2214846491)) (lf 121509793800333) (lf 8121147479) (lf 1080949679992553500))) (node (node (node (lf 1597603) (lf 1008906378532012084) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 693629111553441800) (lf 24741897609229) (lf 24741897609229)) (lf 118211661586583) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 14227767354) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 765696601867157530) (lf 105015777091735) (lf 105015777091735)) (lf 14967070927) (lf 3391851)) (node (node (lf 14429708439) (lf 136355548954736) (lf 14429708439) (lf 14429708439)) (lf 11953940561512599404548) (lf 61030076604459) (lf 12885426183)) (node (node (lf 53330676293663) (lf 1103473178237517846) (lf 53330676293663) (lf 53330676293663)) (lf 6375989319) (lf 206716307161176) (lf 8265105201110486532124))) (node (node (node (lf 11074117765) (lf 13690830900) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 7305577262904345001996) (lf 7449485359) (lf 7449485359)) (lf 1549304248956297302) (lf 3227973)) (node (node (lf 3288473613) (lf 1080983764853276730) (lf 3288473613) (lf 3288473613)) (node (lf 4228341787) (lf 891813892295540772) (lf 4228341787) (lf 4228341787)) (lf 1859683) (lf 3424633)) (node (node (lf 118757323341960) (lf 8855464095949909688410) (lf 118757323341960) (lf 118757323341960)) (lf 12027664488512300269574) (lf 13503521126143398363182) (lf 136348770959466)) (node (node (lf 12013854883) (lf 134701314785312) (lf 12013854883) (lf 12013854883)) (lf 5839167571) (lf 15973728446) (lf 475176))) (node (node (node (lf 9740061023700435124228) (lf 963886874261880884) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450033) (lf 909804095509102604) (lf 1450033) (lf 1450033)) (lf 1558295504352788506) (lf 3260753)) (node (node (lf 5570207763) (lf 9150548936441364922432) (lf 5570207763) (lf 5570207763)) (node (lf 12953575607) (lf 7969903260431649685546) (lf 12953575607) (lf 12953575607)) (lf 125909316706469) (lf 1116978478823964700)) (node (node (lf 18143888236565) (lf 1103500665089097736) (lf 18143888236565) (lf 18143888236565)) (lf 99740291233317385788735498) (lf 2023669) (lf 1026906483658752028)) (node (node (lf 1026915284114751620) (lf 1103500666968145956) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 48933972254741) (lf 3178765) (lf 819749693805723692)))) (node (node (node (node (lf 1138821) (lf 116559775957036) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508196) (lf 1103500668712976446) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 48934106488855) (lf 3195163)) (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388643) (lf 765693303332274196) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 3342687)) (node (node (lf 14295474325) (lf 126458467762266) (lf 14295474325) (lf 14295474325)) (lf 13624713411) (lf 131407143297191) (lf 136348770959412)) (node (node (lf 2080595991) (lf 1103472078591655956) (lf 2080595991) (lf 2080595991)) (lf 1062962225558880396) (lf 7986667575) (lf 116558702215196))) (node (node (node (lf 1409359877) (lf 112155286782004) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 7969741112153366380552) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571270) (lf 3162411)) (node (node (lf 1433745) (lf 15301640250) (lf 1433745) (lf 1433745)) (node (lf 135802505322647) (lf 909811792090497050) (lf 135802505322647) (lf 135802505322647)) (lf 8265145767599913156766) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 8855464088253328293964) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 125908377182403) (lf 16175177957) (lf 14362001415)) (node (node (lf 10625756967207516225552) (lf 1103489670912180246) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 16040714443) (lf 16712130777) (lf 9150611967044938924060))) (node (node (node (lf 13221798021) (lf 15033172020) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 6125012663782550487052) (lf 4228243495) (lf 4228243495)) (lf 14564384981) (lf 3211591)) (node (node (lf 139273) (lf 112163071557696) (lf 139273) (lf 139273)) (node (lf 483381) (lf 828759099599880230) (lf 483381) (lf 483381)) (lf 6913024035) (lf 3539321)) (node (node (lf 118759605043336) (lf 1103463281693196296) (lf 118759605043336) (lf 118759605043336)) (lf 127008023044291) (lf 16040911055) (lf 774704901304713244)) (node (node (lf 8338730055520019054755) (lf 134702925594656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430150867) (lf 3285391) (lf 136347495383080))) (node (node (node (lf 79174032212100) (lf 1117009263874179124) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751783085) (lf 7969759128750899150860) (lf 106114751783085) (lf 106114751783085)) (lf 122610245001371) (lf 3391829)) (node (node (lf 10403094675) (lf 136353133035596) (lf 10403094675) (lf 10403094675)) (lf 12819292319) (lf 1892455) (lf 136348770959400)) (node (node (lf 18143888187405) (lf 1103464381473275916) (lf 18143888187405) (lf 18143888187405)) (lf 981896882577490058) (lf 2023651) (lf 100066027552796)) (node (node (lf 1368103) (lf 134702523793446) (lf 1368103) (lf 1368103)) (lf 1531272257522401300) (lf 3293453) (lf 954857684640104492)))) (node (node (node (node (lf 1138823) (lf 8265096202707324796972) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1103503967650562116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 103367511432038939215151126) (lf 3178785)) (node (node (lf 112711552966797) (lf 8412679167994082541622) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 909808493555613716) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123710025195735) (lf 3424613)) (node (node (lf 10256632915856606773254) (lf 15033253984) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14161600707) (lf 16712081639) (lf 1116992772475125814)) (node (node (lf 6375596055) (lf 1103486372243030036) (lf 6375596055) (lf 6375596055)) (lf 1695823) (lf 16712130743) (lf 10469851164))) (node (node (node (lf 2483134469) (lf 123151745237044) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 972878683709308936) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061472918) (lf 3309873)) (node (node (lf 1695883) (lf 16643981370) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 101166210138144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338081) (lf 3482023)) (node (node (lf 12416376969) (lf 8486511196778003169364) (lf 12416376969) (lf 12416376969)) (lf 125908377182341) (lf 15906676909) (lf 16644137080)) (node (node (lf 2885984291) (lf 134700509429786) (lf 2885984291) (lf 2885984291)) (lf 7584096335) (lf 1941725) (lf 1008900880973791272))) (node (node (node (lf 581639) (lf 16107044916) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 7305604284502109274124) (lf 11879702695) (lf 11879702695)) (lf 15101272277) (lf 3342663)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (node (lf 532525) (lf 891813892429758502) (lf 532525) (lf 532525)) (lf 15504007363) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 1103472077786349576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1035945575395639430) (lf 7584210993) (lf 85765799706652)) (node (node (lf 55528357437477) (lf 134705073340448) (lf 55528357437477) (lf 55528357437477)) (lf 14698602707) (lf 3514795) (lf 963886874261880872))) (node (node (node (lf 614411) (lf 1080983764853276724) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 972878683977744396) (lf 132504104607917) (lf 132504104607917)) (lf 15101305051) (lf 3178841)) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (lf 106115691389105) (lf 13208400242012121219110) (lf 100064886702132)) (node (node (lf 86322065875085) (lf 1103473177566429196) (lf 86322065875085) (lf 86322065875085)) (lf 5167996941) (lf 1859763) (lf 918820090991296540)) (node (node (lf 88859811120682653817520134) (lf 134702523826218) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 121510599237829) (lf 3244303) (lf 1080958476085526572))))))
set_option maxRecDepth 524288 in
private def p20398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ac30246bf80f22dea35cc19117651ade0c88b8e8d6b0e8c5c846b380f22e52035c05900d501c602c807080db0164036407380b201ca0fdc05d03f5023e03c808e843f01f410f415f80f6057a1a9c05f06a50d4602f8350811701e4045436b80fe0daa1a7c05f069d0d5602f835482c301ec0b041ff80ba07fa0fec05d03f9048602d81208247016c091412580b6049208fc05b023d0da603f836886db01fc1b6408d80f202321b7c07f06dd1a7e36886c48d331b4434f46678dba199a341c6c90d05181e36486068bf71b642fd45d18db21742330c6d90d69192636c86608c831924320467d8d3219f233dc6990cf51ab635f86b28d531afc35446a18d7e1a822eac6df0ba91a9636f86ac8d2f1b7c35246478c8e1a5a339c6470ce5194e32386528d2b1a5435c46938d6e1a4a342c6b70d09189635b8624802b1b6c00a464d8db61932314c6db0c5115b6363856c8bab1b042b640158baa00522e8c5d100292df6069805916f92ede1328226968f01745a34b5d81e2016c5ae415d831e05725b3c06516cd2c960428b2486e3021c1b840a581020292103c065040d0dce043837286ef021c1bb420b80ca082a104c06504110836032820c844f02141134221810a0882111c08504450896042822488131624204435d80ce0d7209bc063026d028e04080a28143020405044f58b0e13d2207c589081d102e2c4840a880f1624203440d8b1210322dcc5850b71059e041816682cb020c0b2435f80ce0d7a1b0c06706c10d6e033835a96db02145b64b13863a2c4a5ccc04916092df65be806a82bb01ec075816f02b92dde2608b98953f15041204a6f94de05c40b78a5094df29bc0b98a9e872715041c94199833201741518b7686c7019c1b146158db218525dac4c1036d2ece074811e976300b41a44baf82f206ca5d6c563050d2eae0178348975307140f84afb8252041a300c08515f501de030804900ed02be30080ae88b7116c266462b8c56023a5c1c2611705182635b8608974f157c1e24ba585fa06c22ecc3a90bb12e8e06380e103152e4e32a85e28bb3016403f85d917251a9e36186a6968f09445a346638db6198a5d0c08504ba031a1bac08706e92e7e14080c6973b01645ce4b61815e2d840904b9d80da00241a74b9b81c22e6a1bcc08706f12e6e032825f018d2e660398b5f036d2e5e33483c2972b00d40474b93874201641888350972301641a846038c0602ba5c7c05902412bfe25f8afe971b179c33645fb8bf602ba361c6dd0d8615b25c5c059042200e40354b89897e0f225c3c2fb05112d4e0578b53036d2d5e0428b568c9f1b243274b85838e090a5c1c56305112e0616b877c8c5718ac0574b7f809e08dc0e381ea8bfb17f40574aff815e0f2457f85fa8c0b00dc02c80d302de01b4302810e96d302145b44b7d96be06c2469c2d711a52dee02c80cb011601b45bcc5e70be52dde078811e843b0b4c10e4b7587a6125c2364b7387a20fc25b8c2dd10692dbe16a88e490230b5c4084b6d84ba089a31dc6730c8e17e22fbc63b0d2a17da5b5c0e104720a123c6c2d70f19197604080e1047219722e9c5d30ce52da60e68263044d2d9e12f82068c6b1afc31a46898dba1a22367c6d10d9d19de36e86768c0b181436d85e48bb7037c2ed4b6585ae1d6231bc6d90c6d08060e184fd040118b6364862c96bf188c2f3c6c90bcd17c636d85f09693139c32fc56d16921a6a32ec04f014118e636d86388c6301745b2462b8bf61b642f745db8102011405045d98cbe174e05785db0c0501be31586310ba617642f1865d00dd17fe2ff80ae80df2d7c03746598d9219625b2c1c303f92d8e5b080ae8baf175c057460f8d92183a5b0c60f0d9217fa2ebc5d70c0118fe2ec863e96bf00241a8460b8db2182a5a2c0af168a178a30dc6b70c3518460f089448baf175c308811e969f2d3c3154b5d832e047a5adc6d90c552d6616283088c2f1b6c30b4b57838e089a32ac6d90ca92d5630f81b296a72d1430f4169810605a2317c6110d6e18ba5a8c60b169f1b642f14b4d8c422d2e36d860496931b7c36041f5810a07d2588c08716211abe36e86ae83eb099411141ed83da006c0fa416b810605aa5a3c1c303f505ae07e816a968b1b642fd46bd80ca09a40e282068bbb177435e4b43803a00bc0f54b41810605aa59fc5510b9519162d582c502620a5c15e45e18bc219120e7c1cf03a2160a593c491164d177e1f9867b0b66177c36a4b3d812e0e7259dc59f0b0a0b1c2dc4b39839600c2321c6df0c852cde2c483d708ae123c08b8408966b0f441f94b33851a07e415246c58d8a15b2598c5990b952cbe33a86878dbe1a1a596c6870dbe1b2a595c48b03112ca62b6868b0da21b1213dc28304f6031a593c09703112c96131822096470f3c1f84b21803200b41a1443f863a10fa58fc08707660c741bc4b1d877206a421984b69637196c58cc6b70c212c5e03383b3162b0d74282c5050a1e160a0e5c1c90396160a589c06707660d6a588c3b506f12c3e1de80c6961b15dc2be843a96170e841e3468f8db21a3a584c5410b812c1e2c285990b712c1603080e300ed2c0e030807696030f0c32a8aff8db219a221fc08707660dc221cc43f0af210e257ec4910b812bee133822295f31b3434ec6dd0d392bde1b3846e95eb16442d94af387a611aa10bc1f9042d) (ReplayFast.packedGroup 6 0x2b9a10bc0bd004e081c10b874b0e3e1bdc3a781f90a8e2b9a10bc71b0b621b4c31a82d70dfe1c4410b86f28df30b5c37946ed88c216e2160c2c114ba1bea375c5a1167d1ba61188a7485830b64160456d8ada1b9633d83f08b3b19ec2b642cf8a6e1702151ca99151605c4524429f803e0b2c3938a83053e0a8c160c2d70df10a8e55e86d7017a009c10382ff05820a8c5938c0d18f90a8e2ce854105b61644043808101061bac37486ed0b62134c366869d09ca0e0c54082cf054516760408017010a009c0f8824485831b5c05e8027040e0bfc04080830b0e14fc2e082c1030a1b942ce42c182122bbc2c88729058212143858b2b0e1d1c2e2d986cd0cee0b5c3858b350e191c0632082d70e291b965238a4b05a6299a36bc081010a090c11f853f15351906040808504fe2a2214fc2cb0e4e1c6454186fb053e31d4372429f964e076463e81090e020a3414f86410dae294a54bc5bf04852a0e16c8a5c8583020404182c094bb0b8c3804a538b2216c2521ca9302e2290a151ca5314ae0a8c52e4a678102020c5418a4a8e3716442c6871a94b3134c2734a47810a2964523817102e62a5a523ca5901020214523816f14cd31ee29f81f08e5b0d9c23547278e4e1cb2593c081010a020c3958244954b005c01381ea95072c9c1518a83154a05dc5294b79823a0a9a281c5030b052c9e0408083155a2a1c0bb8a56955f30041224a898a76090a52cc081010a020c52c8aaf02ee2a22559c2451537005c01381f08bbf177c2d84a8d810e020c535c3df095a11f2525c08101062a345258a9b02e629aa546ca8d15651c3e16b870e8bbf178436b401f803e177c577c2db0b3b0b5c37042d1806a01b45bc86b2803f167401280bb18f604dc59b85df017e02f400f808101062c9c3948189090a0b4255ec2d70dfd0b4616b870b0e121c3c386844b0e26021c042808306ce2bbc1688abc9657112c16b870a8e5716fc0c447298102020c595459d8bbe009405d8c7b026e0204041818502761674393c2d70e2d177e01280bb026e31d43728c7b18fe04ec2ef859d0e59177e63a86e5004a02ec63f8109026e2cdc39387190102020c2c88189090a122c394872b07a2112c2ef4c7f98ea1b9463ec08101060612390c72105ba1c022cec59d0b7131ee0408083027a061263cc0bd01620a1a63bc59d08ba16e263ac2e50e012a36546817714b9292e0b78171149531ce13181cd041131c612f8c6c98df014405241d583a607542c14c6d838a0822635c07f075617ea540c37d07062a02634c0e1046a0292526c37f06fa29325fdcbfb069d319e1dd85c898cb00d41bf808c98c711a41b44bbb80862eea630c08504ca031a62fc10318bb12b45a04c5b82062d025b0c05b16c1316627981f098af015c0184c5589be314e2d4858298a309f42a08099048509d62af8274989f068407e8136989b108c1b0c3b906c11a661d9869896c706445b1812485f3068c13282f8989703840524c498922027c0c54c47890e13325a4c4d11691311624584cc9887121c2034c4187be11ea61fc0f702c930f61ec840698770b2c2dc4699863a0d721a5c4e50d321ac21a0c341003a0d2a61cc05107120c5c1a14c3789020f642044c358cee1a74272856b07e130ce2c385c098630f642064c2f826216ac2204c2d87ae102a615c3d7081130a619c84f4984f111c2ef4c258b5604c422b843a98471b342d94c2189ba136c0184c1f88960fc4194839c983b0f6423c4b9f84f22e7a60dc555018d306613f8306982f09fc2b24c15838e08821d6c07f075a17ea609c01903d52c9e2488b27018e02040c44c11862a0d6a353c6a709fd303e02880a2981b014c0f84c0b8be2195a604c351172601aa603c03d00b6033460186b9180b182c2f74c0382ee022a600c58703e12ffe245818a97fb00ec1a88bfb972601b25fcc47f0912059c00c80a297ef01140514bf5834203f40b24bf38b46172a5e8c08b17a206ca5f8c0e317df012c5814bed833a0a8c08f4bcb826e10940ab45f7862a10cc5e541c384a2070c2fb451581a201041c1808e8a2700b407c80fb06c6144c28a858297d712345f4c5890b8118be24785c08643128c26241fb86420c7c2c141998546066431781fa97cf0c641a1468b8d3e1a2c2354b8b8aa617225a7c1bd17162d3c0fd4be5874a17ea5f1c5a3094617325f0c035070601b45efcb7901192d563058b54975b09845d64bdd84aa17fa5edc53b048909b60d5826c97b313041e14bd7861a0d3a5eac0f5026d2f4e0d9808d17a317c43104b0f856e0ad42c1426d84da2c3a5e7c6070be52f36260807316be06ca5e5c3b906b52f261c1808c978f12342044bc5805e07c25e1c31506852f060178344977f16142e04bbd8bf62d525ddc3ef02212ee60b6811a976712342e04b9587762e4618a835c971f0c341a84b898b46172233ec67d0ad92dee343846a96ef03c40c785f30bea183c312811f03620a8417d82f8962f022c36885f2962b0c541a345f7811617dc10f46df8bf6187c18dc4c103650c6618d83190b0508f6027823d072202920cdc19b0bf51b765a88b5c8db70e9c1e246d98b46128c2e446d18bce01aa160c48f03110ae615c857b05811b2602c8b768c5701e4315406780ce2c52037c05f00dd1b1e18e8b16843b01f410e46c581ae0f0a360c3a51711080602f82008c0b)) (q (ReplayFast.packedGroup 6 0xa92419c8571066214247cc72702991e1e68d878711f2241268dc8fd1242111c4844d198782213a68bc44910a534561ba83b5076e33ca689c3d719bd344605c84b69a1f062c06f814e9a1b0ef42e54d0b82222d340d942cf8b0e0b3a367c31706e51aee36786ba9a130eec1ad4d07839607aa682c53d15f9340e18b83769a03013405047bf8a722efa0f1c1e303c21efa67fc5a909c2160a67dc57d0af233ea67ec2e3102933ee101851895f32be42d74cf98b4e160a3f4c1dd0fd1324629b8c90982f14ec60b46e58dca1a8a59ec491167933de10385188d430cac61a467986560fc6350867907e133d634b86ca99e716642e446a18d421c02678c5c90a8a14c23a4c3230e9133be28f8922928b111c2258944992300bc00e8325062e3242676c34309e933ae02780a299d30b141814ce78b4a1732672c32b1645338e18e83b306e51ebe22387ae99c30f446044cdf8b46160a66ec5a70a31336e6608b8185ca2e02596c2db0ec511be596846e9987330c16e82d7114d232e16b88ca91570b5c4554cd987c200c260fc44b0b6a12443668677183d302626a858d1811335e2d084d90a31335633d86a299a7068407e816699a32cb457a474b8e960de247cc44911f1333e1f18582984f0f3c6134ccd803a07c2665c5a10a4922a65ea8154909709f4123478d8f1a0b5c16e88a88f1b20e416a884a8ee31e343b84c278216163c6134cc983d213d25b1c05b16c5331e22587a28ef7112c49347618ef61d823b9c84505b61dca488c0f702351e1e225844512211db63b6878185ca0b5c3c3476d907e0b6c3b647678ece0b5c172878093bf12ec26089de8ecf1d9c16d88388f1b0b943c6477b85ba0b9416b877a8edf210416d876e8ec333143b0487d8896111443e4cc585c20b543af4843859a2842419c44b10c11dc642182db0ee11d863b082db1065330e42482d5106933063b182db10691b4606b86d08e37122c38d4bd1819a2f425e5c1a917952f3606b8bcc8d93035c3644cbf81ae32aa650c0d31941321e06c8c8697a703345e94aaf8b762aba544c0d7151131760d28c5c84eb037413a4cbd81a606ca62fc1ab18bd066612b81988a270eec28945d981ae176263fc03f18fd1c3e2c4870e979303445e44bf989162fe2601c03d18052f860688be0843b094c10e46c181b61b02100c25504011afe01a86be99470e846514c9b834a3252642c0e1193528ae01e8c848ddb124451546b985961bb2359c05b0d71141e06586b2820b0694082425f8a0e097a393c0450e4d32ee1658c768a6b135429a400789fa001a65cc3bd04ce031a65bc3b908463042367c6cf0b61139e0f084e6996b1514659c2ef148d18ce34e8632996300ac00c81f0995f160415f4b5196a201b21a9c30d06a52f565ea815680df0edc133855a800f001c0374cad8b460f7c2568436962f014c08d474f806a2c5a082c1050e9d32ae26083c897ef037c5fb41ef89e6071c0f74ca987b211ea61fc1a5187d329e06883a70c553296270803099470c3c1be836894cf142c5334b25839a2c9258bc0cb162d32860cb8b5516b9327e142853b051132762458c7c84bf15dc2b8857d039e097c1044c9b846a01440504c09981216c264cc4910315321e0bb8c86992f12342064bd3807a2f4a64ac47702cd324e0c880d916c132460f584f4991f15e42c082c2991b0dec1a14c8b833e106c0904c89986e0d0a643c231011532160bb80cd0119320e2d582c29903123c6154bd382ee2f4a009c03d019a004a63fc231011d28be1c78a2e8ba7174c1e3463184a218c25a7c211169d31f629d85c098eb06440db4c0b8b12161c1a34c098baa1b2a5e7c65b0cb22c642ff800d02412ad62be8577087929b6296852b09b213d252fc48d1855004e0bb8012945f0e442e04a2d945a2ad40b98a6c945b05dc0b78a5e9457150404f839c94530c441b44a2789021702512ca27145a28940b88a2a944f289c5148173145d289e0bb816f144d004e0468bcf0221001e009800718112ff601d806d065e19342f24bb389a213925d8c27f06111c8e16b8722973b302c0464b3f8a7e1702595c2cb160d2bbe1868bfc9477083c1088a3a959719341964abd890a170254cc21304222b2a545c53917652a262f4865b173907f62d581fa80df01bc0fe4a838afa16040eb4a81890a062a53ac1bd04b207f2368c3c30da219b2533c3bb06b929761c48a4b862e0dc2524c0b5095a04da523c5a50b951d3e23a8b408e9b073c103474b87c21d261928582816702cc058831700aa00c239ec477087d1c9e06f8b028e3f1ab42c1471d8912132238dc18917fe03dc5a046ad876e0c941b9468d8d5a1a3238cc2ef058a0c1238ac5510e2316842e4470f87ae1c2e2d585828e03134c27246ff826216ac37b46fb8916132237cc5a505de173237bc3df08f21a6422046f58b7e06240c3804d01490d2e269834b0a611bce2a0809f0485085e00c8bb0817f02fc37c8724817f02fc10b46a784de158210bcabd0e4902fe39280bf05ae1c4205fc72505260b0405f87010b0a009c0408025010a16540fc82170a7e1bcc122829b09da160c1e6873d0a8e13543534217842e0b02379c599017d085e3208526817f02f401382070e4a0b04320829f017e021c04080850a4a14fc2ad8243048a09bc0ec82170e3a1bd43a4874d03f218d65698ae10a5e) (ReplayFast.packedGroup 6 0x38144f2813f135a03a46cc860d16961c9c4be803d02ee0442702c5871c09381e2c389cd1c0b07b402481f1038e380e2dd8b050e4e090a700c4431bdd37fe0ef87f68fc3161c2c4893d0fc207844384b939726367a32fc65f09c937f62f88a2a9bf723f4085879a9bf3195432547b787120d223d4c5870b0a1ea43db4b9d81a2367c1bf8b9c9bef0e8c1a748ed85ba23b26fac0d71b2d085e1bd82169be712cc5c54df1818e06946ea47b3825e053a3d4c5870b121ea422587b2974716f45d14def8b7a1332391c0430e4537b62d482c289ff165427f4deb812a091a6f4c5890c5d379e2118b12986b30d461142b38b0614640e782b299e3134c1b3870116f61a6c24a86a519e12f0600d8bc0856709a415982069bcb14fc1234de3891a0ce42034d6d9ada00c26f0c5a3096a1732152c1f90549377e02c80d5049602ba606c1c51819377617783009bb70f5c6e9c5ab026210f2513c589144d342e07481911a1530961eb8c2496f70f44269832b09ca0d9c5bd4ab180aa101a396c3d30e59296e6e98ab114b5376607b80fb08f5375e247840c9bab16f40c34dd382ee296a52bc17702de295a003c3b1000d2a760c980db0c052a562ad83bd0b992a3e1338226950f36342e64a69891a103a527ca87149d29165348a44950f2a740b88a8e94d32a1c0b88a9494b729a40b78a5a956305cc5584dd18092341a6e7c03900d9373601483449b970b1414f4dc981e204825f4c48717d1371e0ea82209b8b0ed423b8a4a9b870ed45254dc18c4a06da6dfc417089936f618883a906a136ee01a806c9acb35940db48918b22163c4484db9803236e2409c2d7102536e60168344915700bc01688aa9b6f05c401f808c8ca7194c2fc431b81b60c6a131ccb1026d07360e68263040d0d8e1d9831d06c5097e12f8c7109e936d618b8d20975714ec120426b84d608320f9c057175607ca6d9c3a1078936c602b81f29b5f0ed41b84dad87c610f26d5c05714e136a62568d4e974f03745d34da782fe059a105c1cf04151bc60428081047e1bc25c8c5111721185e01b80eb02de034c0af861700d936960cf84151aed368e1d78bd69b430e8c20b8bd69b3f0ea4188834e9b3b03ac0c7815e995312f40ca8cbc96eb03f464d4723861a0fbc196441f890232a21eac0e907aa107a382c7230e09056e0ad8b74854b0a4c1524d9b81a606c46b2cb5f00d933161ef84ad08811a9e2ee86a68d771aec2b04a3d946a13f451e4c878bce01b228bc5171ac931fe01e8c8695130e8c5444275849e09d2614c53d185130f616e8cc4819f033c63f4c03819a300a564c47f15912f3e2408c3c8baf016c2eb439780b62f3a1cac3970b7e0e526ccc1911aed365e01d806c97f72a2458c86b7002200145fd4d9580922ce26c9c27d04ee031a2acc5a10ab2172a6c8c0550685363e25484c89837154c60d4d8d85e60bc406344c788be131a6c5c247048a09dc113484b812a212a6c4c05100aa06121cdc081010e0e6a6c3c133087a35bc21d4d8582660afa6b6cd671ad935f600f81548c2f185c2f24d2787b20f745a04ced85ae2152667c4dd14ed0c9e1f08326988316ac6934aed848a091c13c822695d7236422388da9593127c6204ac79606053a53cc5a7199d29de29b8cec8dd32bac3748ac694e3021c6be422b84562bb453c822f159908ae538822b046229da538ca71045a2b22142c0b1017a0a12385c3df0e15360e64883729b03031405c8284979301045e44d7f83462d02609c02b182535f618b80309af722d422588ae90170b8c4054ced803600bc6764d798fc207e449f4d7781d204826bac27f04822edc1834d738a5e087a191c32306e1040603181a70202336409b4d7194621f726b7c3b906b922562c38abc82c7058c23d488f911e2254225889a953316a46b38582947300dc0364a31947228c454c8ac29adb16ac6674d6b9032112c40b4d67852e359a6b4c1a902a9202e16b880a9ac30b34094814e98130a3c6044d4f87be353a51ccd611471359e14c80309acb09ac1044d6381ae2d3a6b0c215041e28d26afc5ab07c60a642c14d5d917e356e16b8860825b04b40a742b982620ae2617cc2f08c9356647488d90896237a51ccad7153228e2455c29b0631213642682dd05aa211a426c8ab1099355e2e381a90571355607c80fb0b05354e247818a9aa32d040c24d4f890a11e26a6c8571a32217a6a5c465029d352606380950e351f5e16b87d691d70b744754d4789161702486c09504fa090a12ec25d050d2406480844712191d3e118874e8ba7157c2e94d45862a0d7a6a1c4a30e29350624a84ca88c7118c61d48f3865623ca69fc4a70b9d34f6224893a9a7709ec1844ca5874e095405744df89be329269cc333081934de31d83c296f72dec34d4ce5815e1a4c24d4633888a3392299c4d30a65086631982188a8f13542ca854709ff07e427f4d358276061a67ec3b5096d1a36346853087d300bc1f442df85be33f442442df85ba0b7a699c32b16e633542744d318a8a12546794d2f818a099c696cbf3096e173a695c3e119bd34a61da83749a4f0f842c14d259696195a16fc2df0fe5240e1e089029a471254298854519e534861da83729a3f15142e4415982b2061a641c13119052bde1e88af69a3b006c01783429a3704c43c34c538b0e1364629481f85c6207a482c28d0b22))) (q (q (ReplayFast.packedGroup 6 0x78c15383b917150a9e27b85710ade157467b82a1023e02ac2a741e389ee28844fe8aef0a22288a0dccb5b0c1608445f681b914ea18c41508a1905f228120a9c4f7137a26dc0f18d970a22178c4d78b5b042229d2053c2a7058201a42c38cb101ce09fc4f780390f660a8409481531376029c08f8b190bd2035c03640a7854202ac053819d169e285c15689fa8f67161442142a7858201a401080250ade15cc22187e10f6604ac1538b9e8fc30b0413f84430b7a13343f0487d81ae0f245c6806c8fc301a43f0487793ca26743f6c12f000d1f86221858719621614440812f1ac22792160c01905022c0c160412f8b0a162409787e1088a112443b47e1825e161443e87e0825f161c2c2812f0fc2111c4a881e10fd904be2c385850b121114224812e9103161c003810d132e265426082a88583257413f889d05420a04073855d058203d407b895912b6065c08f86130ce6220244ec585059a2592440c1131102036c1e584c112de05244b24881805a00642c3858906f60d24051896907062552160c95d01b6161c658895f04fe0a0400c802d004200942c482790aba0b042b18973074e220433583c506f60d244b4837d070625b44aa83b51be2028a440c97312ae00b401080250aea15cc11486390be2300c4aa823512c609540df821f0a5e25b41da8b11018e11dc09381068583255c4ae80db0b7a13244b886c1097e19b4337860f0c4a065400c81b305822c0c4b242c18b0e32c42c282cd054204a435989ad12b21f840a5810b058226ec43ec447110121e631d83c490e70dfc0bb89da90e331cc638824490df00bc00e8aae9057035c6e78d9713d120865b083970e2700441a74473820605921c3c38708e6370a386c347005e36c2381c2d505ae1c0a384c0bd01620204042828904850e6e29e839a8dc31c3437087090e260d9c0438081010629bc4108ab7104705dc5304821810e02040418a6f15210e6e24683390735207e040808517b51a361b3868d08d51fa612985d68fcb290c54247e394c62aac0b98a928fbf05cc53247c7945a293a3dec17103651eae20183468e8b0f7c23e46ab8d320e62308c02f005a0a6a2f0c53b177d177e57c87008b77150457e45258a7e30ca280c53f067e3322255c24501c2028a1acc4ad171107de2c381f68583001c4dd8d9913b90a9e21d83b90879083e32082c083ff03a40cf812083c726e44db80d715dd04362c28589021a21ba0dcc1bd042207fa097c94303c21f8a086c87d10f1001e22185bd099a001a031c057178a0d1a003c585000e16244194007825e0fbc2218109041e053c0ab85bd0b0e16142c4810b021a0a9c166801f05f60d640c58dd5189e37bc0f181b91892025404d80070866018c18a834880c7161c4f48a1f13b225a411c81f1032a281c0e28b7d042627e2003c0630886161c2b78573086e12ac4f489d912d2286c5bf823903e2034c5008307140e0714125826d13f2001c51044ab8b0e16241a041b98b0e16240f6895f139a27a40698051162a13044f581b90c4a2a220f1c443029e375462781a101fa16f40c5801f0b0a055c16680630b0e15c42b785730a020c1c2dd81e3086e12ac13d8ba31736098466e8524895712ac5a041e38866078a2ddc5bd0ade15cc6c98b41095611e41d984368a03076462781a10b0a0b3403184430ade15cc17f8501086e078c63385ba83c7161c4ef81e28b7716ec4258c610481078e0f187e91045140662780fd18b90d6609784431bde24ea153c1090886083c0ab82c5029e04c40978585054e112c16e88ee854f0424221820f02ae0b140a78131054d0aa630887e4854f16f422184cd11d907de11c81ec800f084c003412f88860424107814f02ae04bc0fb82a70b120b5c44442a78b1204c447541f78b1221bc098882a825f110c084820f02ae053c70083590a02018c08e856f0b0a16242b982a1059a007c0fb886f10ee04bc21b85910b621b2c32182a7060e16242c388730f8e15bc25985cb1b2637fc15442a78b12161443b859105d20a9c149883883ef07dc2c2858911950aa62c383bd1b2607b426089cc83ef0a342218109041e053c1ac811d0b2216c436986cb0bba190c15482a705d20a840ab814f0b7a15bc2c4857305ca0b8c0fb8437189e34d43d241f78b0a055c15082cd060e07dc0a7801f00c606a42ef85e10b1230643de81f9104117862c385850a49177e13785710ade162428c8545077a09842b1856117461eaa280c063023a15c42b785850b1215cc3a28941127221c40978131086e0b3444e828d0b22177c15482a703ee35e41748cdd060e0ef42f043599c02110c084820f029e018c08e81570b0e16142c4834d0fbe331c0978131059a007c4ef8941127a21c444e8591051a14041ac85df054e0ba418385e19b26207a280c93f1af2134428082a90bc21aaa663c58913be24e23efc4430212083c0a781570b7a161c2c481a908661f7c6638c4f026e34d465887a5139a05bc4e04cc78b1221bc475c2c511d5274e069806c841f083c22181090b7a1c9c0c584cd127716142c488330216331c6fd420f888616f42c3856f0b0a16242dd85731c0a1f7c49d89d5027e10f4393852912f614444e7820f17e227641ce838311e1083e4bd81d90b1216ec4e982470462083c3de493b9c02381426087e08fbf161c2c487df127607844374e059c0e) (ReplayFast.packedGroup 6 0xe9c2fe85ff0c72179c10f8d970a5e268405389a2840f034c011827f0b0a01ac16682a100722d4435941e584fe161403582cd0252050c0a482a1040208d401180391362266c4e886b301a62d42094c27f0b0a01ac16682a1040208d40118069004216240f28207029e054c0b6817f025227144d88a03053a2742094c20100d2161413f806b004608d416681e5040e053c2c4802102a605fc1508229037e04a44eb89ab033226fa094c20100d2161413f806b004608d416681e5040e053c2c4802102a605fc0b682a1025226d44e48a17053b13046504129804606fc10080690b0a09fc035814f0b1200840a9817f059a0a8411481291376272c0ccc19916b904a601181bf040201a40a785890042054c0bf8229053a26a410e863d0ce604a214ec193040201a42c2827f00d6053c2c4802102a605b416682a1004616f42608cbd0c46183c10b8124840f0a8409d82b1132a266c4cf899901a6094c5a741e584fe161403582cd0542080411a802300d216f4084814f05620b044ee8a0313f6034c1288b4e83c701f43f441998c1a18e410e406b93aa034c0118201046a27fc0df805900d608444fb856300ca28541d381e304aa01f411486370bf6087c0c681950a5e048c50983b5141d01ae4ea80d30046080411a89ff037e00e40108281045201ac2f285ed0c5219cc0f28207033205b414e817f138e063c16e8b7c853b0a744ce420786f615742b186db142906662de85730aba303c0518a0b003a06640dc8a0e8403008c01c827f01ae01b42f1860b0402260c2c282cd040e0a844ba82d1028625ec359897685a3081c4ba85bd13160b060038217899a04ba103c585059a0a842de81490276262c4bb84cd058225ea100c0d7004600e403685e50be208a4168851506f6080413f82290d7e05b406b8023007201b42f285f10a2a0b442f1860b004216f42c28589059a0a8410b82070236052409d8055099a276450e89b7058304bc153c1910249081e11486bf02da035c168837f06f6008c01c806d0bca17c428a80210b7a15cc4d082071345085e0b6837b0b7a15cc0bb887313b2081e18b81988403161c2c48341141506661b98d2106ee030c0b2847a82a7013408d40a780a2161c2c48198804709e413f802301a6032c4e68b6b12f5008e05380210b1208a40a98207004627644c286bf02da05dc58b89a0804708cc43785bd0b0e162429d822900ae0d241bd839900460b444bd40238b0e015c0f881c500461624119886f06920dec01082290aba080458b82d112ea00dc03685ed0ce61b041e28217131a02b44bc8b1108ce185a100c5870b1221bc1a4837b0b7a161413f822902da062435f898112fe085c336862d1306158c58a82cd131e261c1508200842f157436083c5131a0e7c0d28122840f16244e689e912fa1afc0b68177132e06f602a811a82a7029c2c38589047227a4028815303330c5c3db4153814e08e44f480510042161c2c4855d13da054c0368037132e046c04f834082a70e842c385890bda19cc1e2837b0681029e13c827f04521574194803b02a6029c11c806d0bce17b43368199037227b20ccc23900da178c30a823513c600842c4855d0ce61b044f883b503320dd41bd86ed013a0f1408d8c9b074e265c4e089f302ba171c16989e68333119c23b89c1031e162403686170bc617a44cb86150c4a013408d816d0636057c4f780f1027a26b2053c22904fe09e40a9803b065200842de85890a7615741ce80a712fa08cc437806d0bda19cc360898d03320ef40dc898906e2119c23b89790312063c30b8b1712e906e61be8db28333263c1d38d21078a0df44c440a7845200ec0534153807627345b5897b014f029c28a41238b0e0a0429d8b9f1742020455940a7990e17ca010c5870b0a09fc2ae8cb10582029c07a80f700420b340a482a1024627bc4d689c1139a2d743098b190ce617a406985870b12130441582170795049e00c802d068d048e16080d704fe161401082cd0542029c0a480f50582039c2de81271b9e178c2f6860b0ce613340978123135604a62ae8563137a0e9c65f412784fe161401082cd0542029c0a480f701ea0b044e589bb0dba373a010c2c101ae029c07a89b30582161c0938021004a2e7c4ea839f00d2039c01680190b0a16242ae8155068e282c6cb85e30bda182c33986b70792104425c8464824f029c07a89b301ee271c2c38cb113ca0b0401585bd0ae609e409381ab142611ec4ea80d302a6282c6cb81290bc606f430589f716ba0a845b34153805a006460541298582029c07a85871962279407b89c713aa034c4d9807b007201640738d970bc6182c2e88c8b061e283458f8a0e824f26cc2b78575057a282410389f7042206f40cc40a784f200ac09485750ae6049c08381a30ade09fc2c282c100d2053416682c30412069405385bd0b1213242888c2e8253029c1608587196200ac13c81530252050c07e820713aa37544e389e5133a27dc0b78211053a1d4a0a9c58719620b040538021004a2e7c06b802d003215740a9839f0b0e15bc2c285890ae60d1c4f48d970bda19cc1e283c906fa12e44f68465076a0ecc22041538aea15cc083827f01ce161c1608279004200945cf80d7005a00640158589068e0e7c2c385850ac614a40a981b903c7178c6e741b98b0a161c29484f7073e15bc30586610372)) (q (ReplayFast.packedGroup 6 0x30d2438c53b1bd121be1788261060d0a962ca82a490bf071c54744af895e2e2a415cbb712191efe4158b228407120c3df41d78406075a231c59908c50566084815890872c4c1c9483f89a213fa415ccd509c9131e24384c6900b03fc14d47ed891a101a3d5c0550f551fa626c8cf8857f0b1c3f442bd857a0afc13481ce8fd30bbc18246b98b321ae23f0c2930d851bfe25684830dfd1ede16b88068ca70104196865301190b261648c768f670b5c3ea47a9917a0b5c42f46f587462fea376c19103651bae6c68de118351ba62d084a70dbb155c2e446db811208b437446b383f60d6a1cec859109e0cac4284379873a120c1bc83948153113433f86830caa188c1a780ad015206ca330c5a10b9919766548b5f13a518f618d8b4d177518e61d58c628c6303ec66c462d8a76289a314c0f702cd175e02680a2824714ec09145bd83561baa2b9c33b192d15c62a082468a730bbc5f14515834a33f2288c5790b020af2181c27f0605140e1eb8de28993115c615447b8a7e13d21e5c60702210dae16c883e85f3038402780a515fa1972169c3891a050b4607b8da6855b036415642c181b62f92158c05114e10abe01d8070839f073c10442ad849e17fa154c3a30322105c154800f104109e65898279087d0aa60c8841704b10a8e1d18b8e840f064c10342a1862a299a14ec19518d508060ca820085030a5c67d8cfe84f31044233849a84c709546b94259872e0d3a128c06d00120d42119c60f0c460c6c17081b6843f0754113421d834a173210cc4870819069e0d38136842f0e84187836a840f0bf40db4201874a2bfa0f2c01701622c0a0f1c06101c6031a0e8c193049a17ea0ccc31918ad058e34a8670829711dc5a0413f8a12140a097c53f14d9048e29c86f4821b306c2b240a794b60a8a032c2d7100901262d5843a806712140b1402387060df45284021805e074453b8348800f008c003895d0042001c019814b132a085c4ee4033800e2752010c007028a2752003c023050209fc01082a1113a04a413f858500420a84166899d045200cc4c18c030bea18940bb8023113a16f42c38049136605043d984cd000e21dc18d8411031a098a024cc030bea18942f9860f02ee00f42c28589032236645e8831b082212e423287b2806709fc01082a10046029a010c02304fe08a40198065025e012444e895901b60644010814d12ae0ab460380e90d66259c4aa860d046a08e431c896312be06fc0f1821d073e0e944ad8123034a25c2010c27f004601240978959113a04340198065004215bc2ba828104f214ec0a482bd027e14444388209033200bc1cf835c827f15bc2ba812f04fe008c024889d021a052415e89590066019401082810a7625ac1d1819910e2080c09f8053180104fe019853b027d070e0b88b768333064406d8589010208d40a9817f12c605b44ad807d01e22d742eb860f04aa188c4b981b304da12fc4b8404980660124140853b1606011409fcb6904890126024813e825f04340118141040d04362de84cd021a04bc50885850b12346c447412f821a04bc0a8804705022c0a097c1e502a904360198023004216f42c3856f0b0a15cc13f853b059a0ac415681c312b225bc0a78967181a257c0cc8871099a144409784c1087a0aa408641998b1208a411a815312c605fc0df819912b5070e0a2803304fe161416682b1040226440c889a500ca15bc2b981c3082210ec21e81250772183c0918623034a0c6c4c981710e4e25d2100c1450b0a09fc01982cd056208a410b87270401085e0038411038716f42c28589099a1e1a09fc587175100ce0118229006625844fb8145027e26644d78c070e4e25fa019c0230066070c0f28207828625920f2c27f0046227409885850b1225bc6f78786838700cc09c813f133a00cc13f8139028237bc09f802304f228442de826f04521fb44f28b6b0466062c4c189ff019a05dc601803d03861ea42f9862d168e086452c406b8322105c092405d874632aa019c06b004616f42c2858904520794019895912aa01e40668c0712ae05244b784cd0ac625cc12c83a716c610443c3403380d607940a2814b045208042de818b0b0a162426684c1006625dc4c88177000e1e9c22387b4806716f4266805d0452064410389750ac62fc458289a7134200cc12c8383194d081e14082290fda301c03b897c8403262c4dd8c0713490796011856f0aea0a0413f8229057e22744c189b3180e2674094c047160501ae11c823500460794035812912bd0796011856f0aea09fc15f80a78e4e2272035c06b046a158c1038023025216f44ac8963014e01f406d83a702922d8c10b896e8253011470140a792b2258c4ab819100fa036c1d380e90bad01ae2b180230e4e25ca011c0210b0a09fc0118201046a01ac16682a1014e0ab4157812901a6158c0f28b4f040f094412c8a0483cb034c02c89f5135e07944fe807d03222c6465241e58b1226bc3598b5d1332270c0bf8152825301ac13f8585059a029c15682a1040208d401189d1139e09446b140a780d6161413f81290286029c4d58149132a03a44eb819d03ca0b34150856301ae27841d381e2814f079403e806b0252050c011803900b2034c05389b50326094c2b189bd074e321c2ff40a781a6008c0f281bf00d604a40a4820104520644103899f04a601f402c8563134e) (q (ReplayFast.packedGroup 6 0x22bc45b88ad106a078419088b506561f3c274869b0d461a5c33d8633116212b437c888519e61c542a2883f1171139622d88af116e077c45e84e5115a120c41a84e705c6200a273c541177d1396297832188fe0c8426288b108860f3c33c88ba88b7139c22d883505c6200c00382e50ef9116e0ef88b709ce22fc45788ad09ca22bc19588bf094211fc38a88b90f7e116c45844e5916a35ec19588730ace15a437284e489cf22fc45b81df117a147c29184e7110a0bbc37c8cb3094212b42a28d7b1162163c2d786d30d4e0c1a273c8af0b2220d42d882e30d9a200c34e854105ca1df404f8531116a307c2b584e70f9d14c6250871c8a47147c45e88af03be22b429186f9094214be1e088b48a4722fc45b89a9110a16444cc86a11845001e2dd856f000e15c437981c704cb089c54782650b95147e5b888a683bf077c27fc2c70415134616b87c28643116419042c785b20b5c3f9420b90060b8c41a41df841616140ef85bb058e0d2e16b8b2c858f16142dd82938efa0b9441a420b934e330c0ef82931ab6077c661829305ae215416d82d705b2077c1e887070fe61d8c2a0809f0b7615bc1058c1f10ad082e382820a852722fc38288b307a21c9441a82e305ca200c3be8541013e16ec60f856f116a082e38d80b5018612a454341df933a269c1a585230aa234541a08293057e1c1429881df1232134c2cc87d90e720cac2c288930a3e245c26881f917660f341e7869b0416241c34b8ae912761bac27f80b70a5e087c56a41df865626bc3ed858b11320b1c59d82ef08860c0c69981df1035162e1e884d10a3e24a2149c915116e24941e883670b16125467784d505261a3465a88968b171c5437c8923112e0a4e26a82928aa326842a8878c85270a4c2ca869f0d161ac469145518696268c29888dd135e2dba298c8b3135e22ea1a5c99d0a46240c1a585310a521544659858b123223ec48d88f31126134c149859110e6197c48983cf1a86241a2c5c5510b160b6460b88168b17162c2a88cb30b42264c44c859110e6247c6a18901182e34cc40d81df0fb5162e49684d307a20cac38089930d36162c2d285d50526226a268c4d10526165432f4531922a23fc49383d1124a0d9c29889230aa21c5465986d9092a225c668846a8a630f4449384d50b1a14c42a28cb30db2225c3f08c228a630d9c3468531092a1ac437c869f0526225a1a5c90311ba240c291877b133e0d2c38a849505aa2dec472434b86560b5447488e511c6177c6ac8aeb135a0d9c1a5477b91c2240a36cc9270ef6111c48e86d91215240e29188b7115e22cc45f832b07a222ec1b389031172154438a89ab092a2dcc597846a92070cac3df88b10b46264a291c99d0a4626c46768523136626d44d789a5136123f648188fc936b148c4d882d710b926ce2918859136322ec45b88af116626be195836716f634c41a54523933a148c4d3499386ce0cac4c94523935e33b429189af10b20b5c19585a119e221724c9cb7b13260d2a4d7c8bb116e22cc45f836706560f441a586790a8a26aa4d6c5450db10fa601583e8935722bc6bd84470db222c24d4c8b7117e221445a859110e5269e45789a585ae214240ac2d905aa20524d0c9a11159237616a88dc9347238445b49a185aa235a4cfc2d511b1238616a88e0933b22b44cdc2d7109d216616b8858898b1284262499988fe128422184c4932f12b421d433386661fb24cac30d0659264e24a8d1e93232edc60c498f89261702240c481186125fe29f8de88ae3027c2b84953832a06ca27ecacf09fa2b424a7c215146d251e132878e904322b41e088bc881f123c20747e585ee3782375c6eb1b1a2fca12cc2590fc91f8e5fb85db09120e4a12cc7e302ee05bc52a400f9042003c12c454f897e25fa0b1c98b02c6153a1aac3b106a9153e1d3824f0abe153a49bc5ab087a2ad42c0898c8e5b254c4a3894f0e5a24da047c3a106fe0f0c31d808e931b31046b6440b92ca102a1f3c58307cb0f9c1f2803093170e9c2af83c893132c5c0de84f4930f0e3c6074985809e07c23bac2db05ae1dd24c1c3b706e526060428cb8833701ec0cd497f8742036c14e8b968bbf16342ef496b92d62c324bec2e316c91d763c882d90eb925e64bc818492f72c6c4474979950205aa4bbc07d049617fa4bac2f50ab125ce359851892e306940b449698b460c544b4835c89930f5c264845712a2259418a840692df112c59a496d802e37324b5cd6f1569095e1eb8c4284a7095c1298ad28f1f15ec2ba8581043d1dce3b982d705ca1e3a4b4c4b318cd1e0e07f81a68ed31e0c41d82db0ed11e0e17282d70f05259e2c48a8a8e23115c1ad83b906be34243884965822a046401847bd831e1ef230bc18f0c2d197601d865c8553036c154405d81b601724b1c07d1bbd25860668db692bf0e9c5d348eb818223aa4aec3a91451085e1be821692b70e8c5eb4959891a34e24abc0cb1b75255613f8baa92a3115c6ed49438826368a4a0c16f1b3924fe2408c1c9277168c6f9416b834205aa030c0611b2924e629d8d7491df14ec57648ed822e354a475c2f11a5d0e665898398919707b40f881c7152d145623b8514913b014c59c47bd819a1ef2447c1971b910be611c82f89103014418b83890689099e1338c1490ef15e4657426984d208323dfc4d1088e1efa439c32b0896) (ReplayFast.packedGroup 6 0x175c05b822684570204109822b0de11eee2b187ba8fab02d468847cb88ae30b221bc7cb086d1eee0728458881b103452c474587ba11f2027c04f0e8914ee29d87ba8fa7231446388c90f6222223e8c1d504c9156617885588f6b222c1e088868f63294c67a85468f5b1f543e983c10fa116562ca88a30b2622922cac5950b2e2522222c7b50f5a11143d8480187be337a09ac0c707ba0bdc09a421d82d2068c10e443b8062147c07a843a80e300e403847ff9ad222a23fec01d005e021c1f38374895712ac120432b88460caa3fbc53709e907ee0fd843c8e67021c040823b0e651ce639c8a248047008c5268aa28fe724bc47b83c112411fbe29b84dd09e91ce612c82110e71084e3f78a3b1466084c56647ef95b2253c562470d89e61c32359c0cd16a508be5618a73045e2b4a0d3c1a70609143e28786b28fdb034c0db44df89420e7438744c598aa137c262440f966e103a3f0c46515c504ee0a4813b07be168c4cb47df851a33823edc085010209123ecc72714691f3e22b83d70fd91f2e08084388f83219c68c886c8f7f14fc44a47bb903e09b46f580c68f7315ec54789470b951ece24482ce8f5f122c29247a789160b3a3d2c72717e2091a22fc48f059d103e245811708be061c2078c4f067e343c56344b589220b3a1eec4b507b91e4e06d8d0a8d2f136434b40dd81ba262a3c6c9691a89006e0e2801a8ebf036c3af46f581a61bd23c1c1a302d11dee15a87828db70f6c4ac42c1848e2db4122412f8a3604ba0e8c26f0db5036606c81d080430654160401b803600823afc3a317b11a866b5881c88971a8422584490f491d5e27180068ea701541a443fd8b060c641fe8d9089672fcc259845a8ea31fdc16c88388e8b08e462541a782aa1d140d3456b8ad61d5c16c875e8b1f163c2c8889e8e8b055c07a81548e73291452b87df155918464a286108e0f163438347258e4a1d4417187528e4b0b9417387b88e3b1c7416c82d70fdd1c7640082e310491bce379884105b21ff20b1c0dd02c51c5602980308e0f163c2c888a08d3b1a7412047058a822faa352c6a50df91c0641882d711191bf63ff82d910891bde5b9887e8de70b5c171880c8dd7052418246e5894e031a36ec0e10bad0aee2d282c505751b661f1869e85eb0bd42aa8a468d630f9423c46a785c60b5c40746a585c6204a143c0c1016a0a1a351c7b30f951a863d787a68d3f16ac6c3469d99d6090a34dc5370b0e263a281c4570a051a5e26d896a8d1711fc2e0467987ae11020d6c45f188d04d609a81ac8c6718cc16b82e30f75197e6a78bf50e8918ce3e082d90f7118c620480308c2334f449e45e1862a34222bcc241130a090a204cab10811154616b88d0895f1be41de8cb2869704cc2a842c7873a160a149c8fd11e1095e22982568417027c2488188820b0754112400784160b1c082820b000e21c41a5420b85260414003887104150b862d286f9058a12bc25881e11bb9050e2bc814305c215e22e2c82705ae22122bcc543000e041443882de8a8730f43c94105820a336a299ca950b95103634d86a50a650f7625980c6847708ec1bf837d14f508ee578838314f90416003823b022e123c2c485c1020a10321ecc5a309661b72082c48f0af20f641ee8105030d10362478dd70722062a11dc0070476123c2c485430b8108ee0038117047504166bf81050b9908ee6618007091e16242e0840d0af2375c0c3818b013608ec4408345060e00b42e2893f1afd10366618007091e16242e0840d07b2375c0c5809b04760d1418382ef115510366618007091e16242e08187031608ec18382f31afe349c016840c86430bc419045df91560d122eacd1710ad103608b848f081a312447680510689134626887ce8b331844359458b8afa16044b9458585ca1dda141c2830b0913a649d84e88b0b078422c8d3e8ae30b943ca45698ad20b942b5c2e70fe515a64be87628acf1c144c045518e0a24da1f3c70507cd0f9638283e48a631c144c6440b8e0a102a264c705099114be382889c8a471c144b2451f8e0a18c226fc70509bd13a638286ea85631c1415841998e0a0662272c7051b550436382810c898b1c1454c44a18e0a308223ec705150d118e3828d9288b71c146c644598e0a306a1f8c70514e10e763828d6686431c146a4427b8e0a34ea136c705173d080e382826c83c31c1413d40c78e0a031a018c7050061050e1728848800f001c0a141df90b600ce172879c800f080c00381df090a17842cc84af03c200cc16c86fd0e0a0b2c18282f31a7500ce0ef81e10406001c24285e11029001e0f0834b0066080c0038320806700cc0a1c34b03c100ce3828cc30406077c242839d07be168c2568a8d127636a438a803319c61bdc65681431a750e760f082c703be080c0f083cf0f0e119424283410a76170450e82d707390f3e25086fa8657338c23e4203840614b40ef848309ce0c8616381e0840707844d2852d064232ec10183210a5a11642cc81e11876110c4cd83cf0656243a1e7c3cf0cf20fc41e0891e88b30c84231852c86430784190845a87e319e4495432b87822422190c3210a5a07840ef832b05aa235c1e088de86571314221845905aa236446b88db06560f3c1f888e4898b11fc262445b85aa239a190c8e103c1080e42c81e183be116c272820309ca116c66187cf03be))))) (q (q (q (ReplayFast.packedGroup 6 0x15c418b83250a6e13d42bb8c19198515f642d82d7117107e60fc85c48ae315c41b945779686360c2b8cd21076e173a2b5c05f00fe0ea42ff455181ea0c64297454780ae014416045358856019a299c59906b514c61c18b010545145e1ca8393030e0282288c3a106fa1b121d7cb3714be303a135c60b0caa106c1d78713191509a6134826b166113862cf85b889bf137429f82c0866b161c19a833d09d60e7429842bd8b560e7415e803089bb14fc26e81e709e9133e2d584ce858f16942c384eb058d097e24b868c803714dc12f801b0411132624384c887f308241f481ce867f0cd419e839c858f0cfc1fc8337058d133e14c8d8488d712bc25b86f888bf1dd442382e50f210ae60988cb305de191415c85110a2e374a0c4c0850102090a089c491193206240898d7e888314bc217c02f199907b60f682da881f19245cb440b8ed60b5c3c243f585ae1dfa146c28d05810f7e2c685910ef10f6e0e987b8879f00b436c412f89c204ba199c5891a250be61ed83328403036c10042bb85de0aea0fbc1f705f10e160c4818b01ee35fa1b3c4a90df50b9e62286eb17fd0b6e032800685b3332c2e5422388c60902102c2050edd086e2a8821b05ae230a10dc3c111a5081616b82e50f11056613f8b588137093c2e9406585b201944bf822280cb026c26c82d908f614fc28d821b00ca34742d482c100a205641a184ab04820c5404a82891706081428c42258e160f7c11241818096053a0bac3f10d61026e406806505b6088c2d6853705b221c42928ccf02ea13d42be857f09b6207c477809b0302060c57d803082eb21c466785250a6e16942c3826511de090404d872703062f9c0ba85630556291a15ec13305790b6e111848b0a4a0b62047c0d1011d0b6610d82de851b0134378428187ae115c2054225856a1102111c76104371c6403241f587ae0cdc34f81df867e0cdc26f41d79aaa26220bac157029a04c423241598b5234741a1831516d22a3c28c412f852e075a082c5a903ea2c9411282230c0204140e980c5050237b4217858a820f12b437c406582ea0194083845f081e0562083c065025e041c0acc70105b60b5c3da4107825e05d466185870a6e333c55e810705ce2552097c1750b0e122c59f81078e3a01960ba8587020e14fc317812f1986041c0ac80650a7e16442d681df0aba29b42d886cd0cce1574194828d01121eb416b821b0f890a3629f8d1d1b15077e0ef86a284370f041c287eb06ce1f9a0acc1750b0e041c29f8d46825f0564083c63300cb01940ba810705b204bc4bf846a820f05d42078065825e05d42c380650a7e041c6a382d71af5041e03282d9025e086c23d84d9020e0b5c3e941078b2216bc366812f051a019410d847b099e1b0c26c85870a7e0f3c0ba81071a8e0f441fa83c1126a1ec449943f5929a1ec44a5421b82ea019429f85871a8e0b64149817519860ca408383cf00ca14fc42585910b5e1b3433b8b2316e6086c49889350e82168c3d889330ab20f643a2421b865216442d786cd0cee2dcc08383cf02ea019429f85871a8e0f04489410782ea330c032853f0b0e04bc1e785910b5e1b2c32186cd0cee0b6414685c10a6a0ca423d857d0afe15dc26e84d904ca362c05f82410302060c1fa8277020e086c299453585ae233c5b988c887eb14fc26e84a10136362a1e7c06502b31efc0ba4065825e01940ac82e30a69056616c86a480cb0f3c0ba812f05c6122c1b585910b5e1b3433b868910221edc032815905ae20221e7c12f05c60f3c09782d907e914d603283c110150f3e1e7817488d70b8c1fac06505c6202c1e0881285b305d422f8175199e0b643d38cc312aa1efc173c8eb044d0b662c381750a6e2af428d812f05b20a3417182d70d4e2024670880685b304bc1718810825f05d4097848f0b0e2cfc1fa812f05b21f041fa812f05b21a941e0885685b3103c0ba412f90ba0fd40ba859105b21ebc3df846b0b5e1b3433b82e70b5a21b443188650f622dcc097886a88d716b441942e78b5e1b3433b853f0b5a29b442b832907821bdc43a42d987ea11ac37e82e707820b62235c85d02ea16441b585af0d9a1a2433b817509160f3c23582d98fea0b6441b446b88d605643a8446b8ff20b6441e415995ee056459a43f582ea117c6618ccf127213fa1b5c44318890b9e1b587fa83bf333c49c41758ec2077c0ba8ccf170224e42b541758ee605d43bb82e5104d0b6e29a882e82eb05d417281df0f2e05d4172879502ea0b943aa877102ea16442d882e50da61aa42a382d70f1613640ba859105ae0b8c17282db0eb211ec19485b10d9a1a2433b85870a7e1a2c3cc83d116e60d9c2218d4108d50b6e0ba82e50f2a05d417283c10f3505d640781750ec60b9c16d85ad14da14fc3f841758ae216443b18329109e16c417386cd05b6217434486770b0e1fc429f868b10aa0f4457b817507e915c60ef88508a6b0f04414421b85d22de20efc5690ec21f0c10d85350a3609fc18382e90b0a16442d886cb0c8624140fc81de8a6b14d42b8821a8a6b086c29a82e507821e8229ac21b035a1e0210dc827035a1d842b485910b621b34357884f1a9a146c4aa862d10b6086c42a885d06ce14d2097c329025d1f0e3e18815902a1d5616b8754902b0b943e1480f9a32215a141cd8f050520362d6852a90070a6c40046f18956) (ReplayFast.packedGroup 6 0x1bd45534143957e038456b80df0746017c06480b9016a02c43d4827915b6171c573827b02862b8444084f300ca14846b84143849e017c1d681af04ea050c2798a30853b00040558abf01c22b5c56f83a300be157c57386a904f30ba417e80d906021cc20e3c0e115ae037c51a8adf0746032405c80b700762bbc03684f70bc617b42f38673038e15742af855b15cd071e32a895b08222afc0708ad70746017c06481b907922b8425c8515157201ec0c780d9055a2b6c0b5c5c715cd02ae00080b913ee108c287836080030004037cae5097e2afa000cae500022b7c0558a73157e01e402f83a5019202e403780210cd20f0c1bd837f07062b843678adc80df071c1d28279146a038c56b824b15a601bc336866b0cb2198c2f8829d15c20c441bf8d9f0c720da420d8ab908ce05ac553429d83de033c42f8ac283df0dec1c181ee80df032405c89f707860f241bd837f0aba01bc5704279838e0e9406482150cda0f0c1bd837f07062b840f7cadd062e260a0e3c3a501922b9c0e38ad701c628d40f7826795c20dfc13c83c283df2b9c0e38ad701c628d455f805f03de099c3608279842a19b2133c1c715ae2afc0ca80e3146a0e9406480b90a9614c456e82150cda1a441e1849d06f6119c52542158bce255a0f7ca35157e01e401085e312ad071e03c805f049e157c1008abe8157000456f805f15ca038456b8abf01562b8403f81c715ce093c2af8200838f2b841888abf01c22b5c06f8a3500be2b942a281ef038e2b720f7c3a5007614441be86d10cda19ac2a782150c9e198c125832f081a085a0e3cae100fe2afc0ca80e115ae037c51a805f017202dc0e38ad30496176410084f70aba156a0e3c05115c22afc0708ad701be071c038823703dd01c651a8a3100e22b0a0e3c19500be0e9406485e30bd217b414e86250ce611841e440ab81c22b5c1d280c90156178c2f686550ce6071c1e180dd06160dec4c18ae681572afc0ca80e115ae017c1d280c9017227dc05583c3079203741bd855d15ce01bc569897704ce19640e3406f8d5a260c03785090ff9099e55f80df146a08c600489d2838f038456b80dd15ce0e9406483c306f61ab41e4855d157e065406f8a35017202d44fb834f0d6a104420d84f7154e01bc56989630d261274233832306e2160c01685a5026d02ae55f80df146a032428580e115ae02e4127824b15ce2b4c0558373005e2a3a055c0e115ae092c569824f15ce037c0e38a3480032b941d2800104622b8418e80ab14e6037c0708a3515ae093c125836315ce2b4c33689830bce071e04c838904ce2b7451882ae81572b94000823115c20e9405585f30bf2179c339836315ae038c31740ab95ca00041188ae1063a02c40558a3501c62b5c55f824f04962b9c569898306f62c7c0678a2b09062b0c5508dd9038e1c52055c23115c202ac1d280c912ae178c2f6868f0ce60f0c1bd827884630e94118866d0cd6179c32786630be2180c56b80e101c618bc5394603849a093c1258adb15ce180c539808f19462f24233846902da1e0c55c460381be28d457382a115ba00ec1be82af061e085c1978215081908c606483c306fe0df45398add01c22b5c127823080032b941d2800114e6037c0708a3515ae180c06e836315ce2b84150851115b9180e51a8abf0192142a1b1c0c907860dec1b1450b80b219b433485e70042000c0364363887e27dc06e8ae70a161ab4400836280032b941d280c9017201e40008aa700b6067c2fd86030cd2191c1e1837b07060dfc56e8ae1087e119c24d8411182100060008abe84630a84573408f85422b72000c07915ca0e9405b862b08221b640108059000228d40718ad716262b840478229046208b45618c1515a51b66064866907860dfc361cb1315c118ae572819500f20e9406486c30bf63394334846707860dec1bf862a8d871cdc39d842909951ac655086af8cce2b82315c43f15c1174e0bb8b551b31018e0718ad700be0e8c55f80df14e601e42e985ef01b22b6c031862a8d53171c56d46a78bfa0644352c141154d018e0718ad701be29cc55f85d30d4617e433983a3019212fc0ca83c70aba018a351c0b906f60dfc3678ae08ba7012c34f837b06fe2b8418b85d30686100c550469f9456051c55040638096037c5398079157e038c56b83a300be018c5708317028e05045508aa701d2174c2f985ef0c1e03646458adb0c57171c57245d38ba631fc2798ac280c70e8c02f80df14e60dfc03c8abf01c62b5c0648063158600fc06782310bde17d42fc862b01b218943398adb0b8e2b9425f8b0b08c309c40db406389e614b423080628d1b0a8456f466782da05c455c80f71929191664d8ab88c672e9456d462f92ae28d2300c47702d517fe4bc8bf48ba70d143d5837b14562a822e7c6690c3e035426081b704e632fa128c3a301ae0f0c33686590bce09422e2c4910a4916e646a82d7110516a60698bbc821713cc1a04023802e009437787430e2e1d1c08d810b00450ec623b8dae82e705cc01e80eb00f6017c1d8824f015e17f430d85f102be0234233837b06e1097e1e9825e8b3f01f45ee43038b0e3412166c2cd0605166642982d71161163628e8006859b3064166444b83d2079c0184445889611122c5c1c9100915de3eb87cc80e7034c03945718a6e15c427a8bf10ac915c65cc8564864b)) (q (ReplayFast.packedGroup 6 0x5840708ad700b2018c55381910746032402880710bce25dc569808f128e2b6a038c069000201c40e48c58811f01a455f8cb715be05840708ad70746016406c85e3064601c2031c06900b22afc0018001019202d43bd80ff026e2b6c14b80631542055c01b8cb700da2b7c2f183a302c203841588ad715c201fc06c40638002000c05a80ff026e0a5c3bd8adb157e02c402a813d01660e745718ae100fe0e84031816d037a0cdc003406383262f3418d83ad0c462b5c10a80e114e5003e23380aa800b00042bd8581016e27dc114822d001d000e000841100062b740318a351bea178c2f485ed0caa182c312867312b62b7c211843315c62a9c002888f15b62ae40ce8103011e2afa055cca315c1023e2608cbd0a2205b464d8ae080c7000c56e84110192037c0318a73157e2b7c211843315c62a9c26081910ba62a84023808f0be617d430786830c4a223c22686ed15720fac0b68910811f2f240b68171187e2ae2031c00315ba037c5398041070610444ad86570cc617c40f7400380060e9c1d1868d15cd003e6e38ad2800710440018ae308461094553800f146a002455f400f95be03240718ad7157e0644007824f00c5000e001808f088600042bd858101c62b5c55f84c1015610f418a8d6f09ee171c0b18ae681572afc06f8a7301c62b5c0258411000215ec2c080b113ee03fc2198adf02722a840bb803d173a2b8418b83f100c2074c0e8823f103231143ad408f8006104400080b5146a2afc260808f154e0ad407f843317962b7c02a8a890c4a1a1422683eb0156063c55c8a4918b502ae5dc831a811f2afc26080c9032208cc002c4110002223c62f8ab880072afc56d84110192064c0028a3501c62b5c180824d00062b8c211842515be003c5534003800a28d40718ad705fa09340c9800314e6130403c872f0d6500160c9800314e601e420880c900b200d40048ae3098200144e985e30bd2182c2fd862505d61ef465e8125157205b45fa8aa68007032406f80e1146a2b5c55f82fd0326002457186c9000a000c1d64009884609d456f400589823592000c0c9000202ac57180af146a06c453980e115ae2afc26080ad15ba081c04780050012274c56d85e905fa064c6e0408f93ee0e9c1d183a115ce2b7c570842b08620e2438f4009836229cc0558ae3015e28d455f84c101c22b5c000800510fa157c0b54005840e10440568add157e02bc51a8001016227dc01b803915422b0c0028ae700122b7c37a8aa7086a10b42a84009815a023a002c0050012000c103841101562b8c0d88a73157e13040708ad70002093c06e8c930cda2a9c32c8433069e2b7a103c0ad15ba02ac57180af146a06c45398abf0982038456b80590002032405a80b113ee0d8c56f83a3040e2b9c127855f01ba0aa443e8669154e000c01b803901b217ec5ea8aa115862b6c0c780f5056e2ae418c852f08ea0b42103c36315be0e8c0d88a7301562b8c0578a35157e038456b8001040e274c03980030d520eb602c819301b2173a103c1b114e602ac5718abf0982038456b8001019217a431285c7040e2b6a1b1c0ad15ba02e460840ad81562b8c0578a35036229cc55f84c101c22b5c00081c71bea17a42f686250ce603742888ae715c20d8c05687ed06c30bf435442d587422b820d8c1b1157d06d64fb85c0836302bc51a803501562b8c00084c113a617942f485ed0be2189433987bd157206d456e82d506f60dfc0d842d5819202d4515808d07862a841d086ae836b02bc51a80ab15c600d44e985ed0ce617942f884c1000202d41c18bc90a2228ac35840cf8cce2a82057c0ab15c6000406480b501be29cc55f84c1015e2b741c180cf02da05dc0b88aa11572199c3148ae108ce0e842078ca2819f037c53980af15ba0e0c0558ae3157e13040648bc90bea17e43128673078602b418d40af815e2b7c00080b913ee0c5429a835a815f037c5398079157e038c56b80ab15c6000406480cf15ba0b541bd837f15c20c5c6e183b108ce2ae40b8818f015e25040af8aa101e209ea057c3a300be130430e861b0c2a19cc057861f00ba09c40da42d587462afc06f8a7301562b8c000875f0cda19ac32c86630be228ac55081ef00120d3c157c41704f704e455341ef81be29cc55f8a2b1542032405a808d04f605b40b88467028718a455c40cf957e037c53983830ebe19b432c864f1b421c8c5538139154102ae00080ab15be050c53982af019e2b741c18abf01c62b5c0f78ae705aa257a0f7c05f07460e0c3548abf01c62b5c03c80d90bde1a7a0b9c757065d033e1578abf01c62b5c0a18a7301562b7c00080c90172012c067837b06fe2b8418b83b106862ae4201818f154205cc0f78ae6819f0abc0718ad7028629cc0558adf06462b0c06785f90ce6257c031c06315cd0c8e279800685ab19ac2f8869e855f00040558adf02862afc0b0ca73146a00d41d180c9042a09d42f986190c461994336817b15ba05841e187bd06f60dfc14ecab9036337145704161819212e43ea846704f60dfc5708477157205c40c781b105aa058213dc0c9016a28ac046895d0d6105ee0bd8be0828702ac00080c901be038451a81c715ba01440a1807100da00dc5508403021602643864143800202ac56f81c715ba0e8c06485e30bd617b431f8673053a0f141e4837b028509d62088425035f) (q (ReplayFast.packedGroup 6 0x11940a38abf146a018c2ae803b01a601b42f6867300121b045724063802a2b7401c8073028e28d401d8abf01a604f455384650822110c084806d0bc61794305864d054e1adc00880f30a5a138c5fe833106f60fcc33d86d515ea1fca01cc00715c601cc583883305ba0b8c01c8d5917621a8201cc073002a2c1c0598add15c628d401d8787082227dc17182e50d421afc26e853f14e629b4040804d0472147c56b80d500da178c32a852b09ee169c06783530a5e0d5c56f401581062b7c031801515c600e457284130b3100e600a807300c62b8c3c3808315be166415784e10ffd005600a837b00e6018c55f813d154e06440a38a3501062b7c37a841b15ca001c56f80d308ca14843d484f30a3a16dc5618dcf0bc617942f386550be200e45708c390a2a29cc4b08ab8807315ac6de82490a962b9c2e38a94802b051c51a807300c62afc069813d154e1194221808315be017c02a8329021227dc6c8834106160c5c570807f07521bd420d841d0832148414983f70cea1a1c08585b715862f9c01c8dcf0516178c2f2856d0caa19240e086b5002a1354078846d06dd018e0418adf0822018c0a38a35027a06bc55f40638822020c56f8ae301b228d4031837b157e0e8c3af866d0cb2179c118834e80c7020c56f80730002364418b8ae100c6367c539865b181e05fc3128abf02da2ae40c7831a81b301540008b02819f03e403989f701b9020e02a807313ee2c5418a834306f6020c55c80cf037a00ac07c80f5154e036406ec4d914f235542cd87870fc1036618a869906be0d746b78b9515c21044062839f15ca223c234860d0cc60db4113863480cf03d4553819701f603e418a89f709d6019c28286c71aaa0e7c1dc835f15c22b94208842708d2223c57186130976191c24d408380e6015458a8315068614f404180f709422624067c07300aa2c5418a83430a7a27dc57e40b797de0552039c073022e1db2055c411082a0d6c1dc8ae480e701cc0558ae28167000409440af827228d2056c5f7179e2c72055c4c1157d01f61ca83930bb501ce03e837b08ae01ca03ec40315ba0fac22b8147146a00ec6fa85e50c9a26541968adf061e1b0a039c40315ba0fac03e8adf028e2c4c51a8ae1007637d41be830f00e501f62018add07d600041868117028e175c51a8a73007637d41c1807395961792031cb9312ad018654d8440807f034443c808c80070e0c329400180c229cc06f8a3500b2038456b800315ca2afc0ca84bf007e0e9400080c9016a01f45698063046e28c403985e30bd217b4312867318b606dc3608ab904e2066a03ec059032a12fc1d2807d0496258c4bb82010c4a179c0db827300e5018e00080b700c501860018ae5157e065425f83a5019202ac1e1866f0c4a06cc0308aa1157e00fc05a816d02e2050a055c3830d462b72030c00315ca2afc25f83a5019200f40bb806115ba1a8c69b808c80c7074c110403f88ce00fc0318ab9015629cc0b88abe8157000c000846700c6107c55c803f02da2afc0b78aa101f2054a031c03f02da000405a8472807f00fc55f4061870634dc5e4403f80062b940ca84bf019206cc0018ae5032a12fc1d2861f001f1a3c24e400580be2b7a001c0010192000c55f8071000a2b7401f8a351bea00ec2f185e50bd218542f88625001e2ae40318bc91b3606cc53984b901c21f5456b846705fa057c56d80f100c1018e0028add007e28d46fa85ed0ce617a4312800100062afc03880c9015629cc0708ad700c61f5425c80dd036e0d845734063815629cc55f800f157205bc550800101f2001456e803f038e28d46fa85e30c92018c2338ca315c20c740a98711179d003e0028add007e28d46fa85e30c92018c00080b50206059c64d800e8157001456e803f146a37d42f1864900c62afc00080b502e202ac55c8ae10206059c045c467194500fe0318005157e000405a80df14e600fc0b8817715722a840818167008e046c0a38bce80c7001456e8abf02da018c04580e301be2b5c539872b07062f2459e85f90ce6257c57385c715b60c0417e88d68117018c55c816d000a2b740008003157e01c40648a351bea00ec5f085e30bd2366c53986150c4a03840d98ad709720bf43ea8adb08ce1dec0af80f1154d018e0b6800515ba00040018abf00e215ec2c080c9016e27dc0318a3500b237d45f085e714e603840e38095012e2b5c6e3873d15a62b841d0897680c705b401fc00515ba00040018abf00e2032407180df15ae29cc1c18bc90bea17e4312867312be2b9c2e38632800b00040018abf00e203240318a3501c6037c0258ad714e601e401f8ae3196e2b7c02f83a3015a051c550803d000a022c2f782790bf62b6c127816a815b05b40b8817715722a842018910807f018c51a80df14e6000455f80b5007e05b40b88473157100fe0318a3501be29cc0008003157e01c418d86270ce602b401f8315062e2b7c570837f0ebd02b655f8001000601c42608063146a037c53980e315ae00145e840718326064456d80618ef62a9a01fc0df14e600042bd8581016227dc01f803d15862a8407c806080c701a4031807102a902ae0bb80ce811f185c55c4071957e018c553819100d2016400080c9196e2b7c1d1816101c2014456b80710bce25dc56981d3011e01fc03d8ae11572040c158408f800201a455f8cb715be) (ReplayFast.packedGroup 6 0x2b744ab80d90bc617b41bd837f0c2a19cc570803516262b7c1d183c9097202cc57285151b862ae42338941157d02ce3608abe815700245508411085207fc553408b946a2b0c56b8a310e9d01f603e83890002303c0048c8100020e24607808b090a0b4a045c001071231bc0288317069214fc0da407d88ae30e201ac3170822002455080351bce10a45728aa7033e35dc3068b190be217a44ab8a3500962afc22b8c8d145500d601a8a3508ae01f201acadf0822022c553842515ca2afc0048aa102ee12fc01a408b8dea2afa03ecc3914e60c5c56f83a308220024550804b06860dec03e8ae3157e28ac31d875e80fb00245508141157e2a9c5158191011617ba035c433162501a64a18d251775019e209841b0d4a2b8a00ac015062a3514374835a80c70dec1bf834300a229ca020c009154206a40d28aa7157e2ae40b786ec802b12e456e801500c6063456e84b900122a845898ae106fa2afc5e98a7306ce1f8a00ac01515ba12e455f804100c728d401c86c280832c4c3528add15c20df41d0807f01b612e40048aa10002016c0c88bd314e602043f1816d0dda2ef431086270492198c33980c7042e0f1c1dd854915cd00e66fa8b8d0a2100560048aa115ba00045718015154e03a455f84cb032218f40bb816f14e62ae40d28bf90999005662284cb157e2b74571800915420fbc0ab879703520024550800102ee05bc5398ab9008a028c5fc8b7500f900260048041009a01ac56e8015154e03d401c8c47027228d406f8062802b019c51a806901ee2ae400a8adf00d62b744fb80b71bea0e9c2f18ae70c16144c208888e80cf01a400a8adf00020024026806b0082132c1dc80f7005a019c1ad8a731592175c58f848900f901a608e8041001201a451a8047035a046a034c04d00d1018e0a98a72807700ec4e9401580d601345718041001212e403183eb090e101c07d8015154e105c6df867f0caa182c1358d9f111e2b943228ae0802b0024031806b009a2f3c1f58add008212e40008cd3157e2ae409c8a350076034c03685e50bd2193431289950f7a0dec00a4063808202ac539806301aa2a9a031c04d15c6105c2cc804d15c6105c08e80ab14e60d340358add001210e424f84a505a2018c55c40ab809a2b8c0358add0082002425c83a30072034405b83c3146a19b409c86591b422a9a035c04d0012038c0558adf00d62b841c384ca8157038c2028041015606f2035c0410002038c4c38a73001211fc0268ae309720ea418880b3146a04e45538417157e0d3c0c880cd01ba196c1cb81711632189455c806b18ea18a417581a315b502ce1d480410002038c4c38a7312ae17b433980b281c7013426680088167002425c80d701e602cc1e140df92ae17b433985e90c4a032c020800909720f0c1d283a115ca2b8464d80df157102ae18a804d15c6000407380f501ee2a9c55c819701e229cc05581210c2619cc07180f3808200042eb80090972035c05740f1862a019e07a8aa701ee2ae40cb80e7009a2b8c00484b901560484307862301bd0136020800913ee03c4026806715ba01542018315037a2c546c880f9091214f41cc86ab09b229e2033c0f1028e28d405b83a507422b946f38ae0809b002400080410bae122468080f1009a114c2018842809b002400080410bae122468080f1028e28d40268add072602dc1d28de715c90136020804d01e20c540de834701ee019c55c40f18012051c51a84b915be0e8c06b80b715ba100c078837b04a20f0c27b866d0bce255c6e78a7315860e4424484f3177e14a2078c0b715ba035c0208009097200046078d9114e60c5c13340b78082002425c80391bea2e343624041801212e40b6804114e605fc55f8ab9031e02dc56e80db0366188c2f38df5146a03c40a38ae281e30dac00440b7800202dc071cbef146902de0208a73157e05fc55c818f001212e40b680db0366188c2f3800113ee373c561823d1a8d02be1bd838905aa0f0a020c00902da12e40208add015e28d455f80358196255c01a85e915ca18944a940af957e00240208add015e00040a38ae302da12e426580b715be0e8c13d80dd83221bb420b808b0c3d02de2fb80b680830104057c0cd157d01060208ae3028e05b45f08a34808303745538041015e2ae400484b912ae17a431280df8f7a2afa020c0dd154e03d40b681a1157e01041c08ae1027228d432e814b15c9010602080d9015d0376004804102da12e41c1808d0bea18943768abe81b3255c0658bde81ab03d40a940cf8492031a059c37f14e5022e32a860b069e0044090403581b600d44ab85e50bd217c4312808d18ca1ef41bd829c80d301a40aa4083877214540d28ae1011612da039c001055a0934573820315b5018e4bd895a807300041bd8383002b175c5394009957e00e40398063027a2a9c0c8800908ba00040a38a35002a2b7401d8059088604246fa85990bc61794305864d0106013468085d702a624441bd80e71572047c03d859701662b841c584e681671924187821719460cbc19685d109a60f4459a82950b39020e56e817b14e5018e01c8147146a002400a8add02da018c5f08a7280c705b4000817f03062ae4031807b031e1ea40a380db000228d402c803b1bea366c2f185e905f618940d983bf0bf60924138828915ad018e0918bbe801300e400a8add00e6)))) (q (q (ReplayFast.packedGroup 6 0x1fc00085fb049201cc0638ad7077a2b9c2cf854b15a600841e24011816e003e0018ae1000a2b7c1d4831115ba003c33585e500220d4402f807f1bea036c0dc8a350d4e157427b82490a962b9c1de855a8023000c570800515be0c4432b800f80122a84021800315c219341be8172801b001456f800315c200245508411084a367c0208aa6800b00242118cb707720d6c18f800504320052002cc4d0b1a001421183b906b60c7c00e8001001232dc23284811bae2c7425b80a3029a069453980a700210016626842307720d6c0008009196e000c4fb83950db60054232859b000a120c58e88f8800b0ee41ad801d0052145c0d280c712ea14ca001c00915422afc001804b14e5000e01e8abf00062b740048aa10002036c00280c3073e0ed4572800d032a12fc0d9816d02de2fdc0518ab9146a00646fa81670bc6119c0074005957e000c56e800500122a8401f80350822108c2128adf154e0e8c5eb80419636366201ac035007e00140048041146a2fdc02284c3030e11dc6944045808228d45fb803f001214540c3848506e901061d1800315ba0c3402f803f092a2afc06d80091542010c1b28df515de178c32a861512b6164c02084b90a2a2ae403d80eb031e05bc302815f02ba174457983d3051e135c594404180062b746fa85e90c4a0e8c02f803f157e036c04380091542000402080c70492011455c847706e9011603d818f02de16a201fcabf01b600245508ae5032a12fc5d7800d8c3e003401a800315ba188c2f38df5146a1964572806712b500d65898ade80430dec634400d8822000c56e80050caa182c4ad8adf084602ac572400380122a84006800314e5003602880010712028c6378317068625fc4404005801201ac5398035008a01a40028add071200fa002c00d00d201ac5398035008a0084572800515722b8c0048aa10002028c1c48a6915ba12ec1f78079089a114420885ad002a01bc222407980122a84075868116962eec037c16f157d01a60358a73006a01140108ae515c60024550800115be104c03480a306f60e2456e895b1bf21c8a034c02115ca2b8c56f841300122a840028ab901d601ac539816d00d22b7403e8598806b0084572836500690086010806b14e600f61c6838b036900860048aa1076a001455c806b14e6008400e804506e228d42338617157d00866da8add00d629cc00080a3001b05b455f800915422b8c0028ab901d6063c31e4005800a2b9423b81a5001a05b40b4400d95c601ac539800515ca0ed423b8a5d15ba002455083ef008600345538abf09821e4a006c0050c022b92002c06b14e62b8c1b28009154212ec03c8abf032a01bc06d81b30c46187c313860f0d0619cc6d28aa70342003456e83890d820dcc1d980050079003606d84bb032a06cc31386730c461a0c303861f010e0d940048aa100022eec360800b001a00f4067802080f301ac539816d06ca00d45fb838b0bb615040da4035946a035c01a406f897a0024550830b062e0c7456e8adf07de104c054406b80122a84001c17d000501760048aa1009705dc001403595c62b840048aa1146a00dc02c84bb074a01b443e85e30bd217b432a86850ce60f0c1bd803d006a2b744a18ce315bd00f63478655074a12ec57083b3076e2b7c573841306aa13ec6fb844f0a9616c424c8313033611ba01acae3097628d41d28009154200dc03685ed0ce60f0c1bd85e30c16369455385e90d0a21f42ae808700b200045258467186e00d4063824903362ae407e83411a3a01742728adf00ca104c227403580122a840d0808f157d000e0048aa1000603a455380eb157202242ff4003800600d40048aa1007a012c51a80d912ae1afc1bd85e504522d2c08883eb00d613cc0f9406b84520224000808b04ba08ba02ec37b0f5200fc1a08b130782015c2088065089d012e05b8002807f0c5c644843e8023000c55f8141154e06440048aa1196e03545728b13097e2b841bf8bd280072b745e485ef0c9217cc3038be1146a0e0c0048aa1007a022401f8ae300060fac1f68011021e012c56f80d5002a2c4c2cc8ae1072a328c47a8795092e06140418ae480972f242f9864f0cb217bc1c1807900be0c344ad82a3065e17442c981db05222d22008c009154203a43524003979217cc30380d1007a000c0088110807f2f242f9860701a20fbc5dd8011000500d60688009154200f401a8ae3007e2b741f78bc9000617cc00883ca807f15740048aa1007a012c570837f074200fa025c05d062a00d4571855d00122a8401e806b15ca12ec1d2803f10fa0dec51a843f00963222035c05d006a0024035815080bb00d4571855d00122a8401e8adf074600fc1bf8ae1062e2afc1d18009154200f401f837f15c20dec06884c100ba19bc31281b30f7a065455c83b115c900d62ae80d100122a8401e80b300de104406a8adf01ba2b7401a8abf02822b84553837f1b32301404640dd8746037206ac0d100122a8401e842308522b9455380ab01d218342f88b4b179202340888add06f60fac0258bc280df15740688009154200f406a8adf16262b841bf83a1011a17bc2fc86490ce60f1c06f8cb700dd037e25c8b1315c22b74651846700de31341dc85bd096d03562ae8009154200f41d180d515ba03761c1803e81ab02cc05bc00117dd02ce2ae80d100122a8401e8a3517c2) (ReplayFast.packedGroup 6 0x1ce02385a50fca00e402f82f50a36010c0178131198a01ac609858700e637446a8814510ed01ce29b80390aca1f943dd406b8a6e24ec13684dd012a01aa038c4db064d011e0028521008e0194177884c808f14dc27a857f05ea146c6418043841231b43f740359afe36a40b2402f8072146c49d835d005e007429b878d09b613d40f5852502b21f94136805f0aca2a3c54b80950ec1001601c805f0a3614dc49d80050f1a0d7434c802f003a136c1ca84f5013207aa002c03900be001404b80990ad1001618180390fca24ec002803509e6011c39240358a6e010a002c52100721f9449d80350f46218400281dd03b22074023c26d1bc900d601c87e50a6e24ec01a804386f20e54023826d192100d62c380390a361f941bd805f019224ec2ae84110b4a0cf419c84eb067e357c3858cdf0e96046c0b383cd006a1f1c1d183c50cda19646cf8a6f156e208c54840358ec61e743be8c090f3d00163f2805f0a3614dc49d803501ca0014021804709e61bfc0b38258808f14dc17a85a50b0e0de41ca874919221e3c1214043805600b419a8378800b161c0238503028e001408d40358fca14dc49d85a50b0e09b42b183590b9225c44b38035072a010c27582591abe262201cc0b100720bbc6598641175a33a201cc03906061d8201cc0710a421904552803880e31c0c390406f8b0e357c1ce8031038a320a036c2ef05bd01ae132824280d30b5c466406780ce06b4034876900d2111c3b3406986d6019e2cc8449007d018e098858b0202160a02fc93b0fca0bd406340058032001202ec7070b29016e083880280b316ac112404f810a08aa025c3e103f50116210832a8087015c386404190b222da01fc85705ae22d201ec48d0a4900ee1dc8c66806f073435e82408047161c29b868b0f4e1dc43d3802305ca3302011c03b006e146c3d3879700461e643ce87630fbe1dda011c7a700461be42a1403b8a42357201bc023098d00a62e6877b0b05008e0118cc3006e14dc18385c70ac9008e2518521002e009c3d9802303d600e2011c5210b0e32740148081004a005c04287b31a5214dc5f484ab162e0d0c37080230b321b9c61387348073019439f4037894e12a40f0403599222c42010c5870fd1005610884fc80270be43184011947a2902007c459182d003610685a10e99002e29f8244801312cc5c44005804a00ac1a5400387ea1d92000cabf000200140ca805d01b612fc539800d15ba00241bd8c0f02da06cc311800b00ba29cc0068add000200241bd8c0f00a202940018ae1062a018c4bf834480130174539800900b21f62004c005097e036c0018ae10756065403f80091542003c0bc8bbc801f003456e800f154e004400582a115ce093c00a8ad680172b7c0018ae10622179c32c80db00122a846fb800b147228d2008c05d14e6003456e80510102001425f80db032a12540018ae100122a8400086230cda06cc0db8b0b02da05bc13880a1130e2ae456b8235047203f46698175150611e2007c249000a12fc06d81950002003c56b80130aba005457380110c1e188c5c381b68023002455080e9001a2b740088004802b0174539800d15ba01444fb825515a628bc634401380122a84074800d15ba01745398005097e036c0018ae1075606541e3866d0ce219bc30786950c4a366464581b308222b7c0b68c111a8a32141dd84f715ce18d42a6400f80122a84074800d15ba001425f80db00062b841d5819500fe026c573800f078e19b430780119b32322c20885e115bd003e0048aa101d2003456e8005097e036c0ca8271036e0a843118adf0c1e322a006c05d14e6001425f800315c200e43ec400b80ce00160018ae107420034573801115b6001457280090002036c005801304a600542b3400b800a2b8c572800315c20024550805b0016017c5538adf001e2b741f78034802b06a40a8401395ca003457383bd00222b6c0c9800515c6000c570807f00122a8400085fb0c3e01745398081002605bc55c81a5018e098456b82fd1769004e0c9800315c201fc36f400d801a0174539400d801a2b740088adb04b600145718ae50012003c56f805f0326000c570807f0002036c2608a9d177a19cc0b680af181d00360088adb04b6064c0028ae300062b8403f800915420fbc00a8a350042002c009800c806b0df40018ae1061e00245508043065a192c32886490c120da4088846702da05bc6698ab880270e04009402180062b8403f801115b6064c12d8015146a0024550872714e603341c08dfd0bf9005602c80d3168a00ea008c00515c62b940018ae100122a84000805d01b61304539808104062b9c0088a35006e00e44e9887d15ba178c2f6855f00a218dc3398ad7015e0294634804f04522b4c56181bf04c5004602e800c801f17dc0a8400d8e4e29ca002c00915422b940088a35006e034c03685ed0ce6178c30a860b0bce003c0018ae1000a2b7c1d4805f00fe01745398051001a2a9c0748191023e17ec00a81a503562ae456d82ed02b90036572800f00ba29cc0288081001a16640028adf00062b841d4831100122a840088a35006e034c03685e30caa0d442c985ed0ce6179c02f844300fe00044fb81a9002a063c038819315722b6c07e8c4f04060adc573831909f200c40dd85d101da03bc33e83d4802b02040018ae107520c4432a835100be)) (q (ReplayFast.packedGroup 6 0x314404c80131321005600c853f003a37a428d86b918320ba4002805d00ce16bc36580150c8620540198b330b09006629f801d0a3609fc01186b9007a16e42b285450031007601680230b0e31f4249800d04fe190429f85650aa6306422d85c3003900b6011800d0c8209fc29f84b50aca154c183845b0053007c48640278b0e005c3df862d05e2190463e827f004614fc2b285210b86171c232801f12aa2a5c0f481e709da1c9c1f2802f0052053a00fcbb716ae333a00ac6410a3600142d68c1905d2008c02e85d50b661b2c32180150d9a1a2417982f10b0e09fc29f85650b86116400f803d003b0074628401f84fe306429f8565004600fc03281e7003e20d43b1815b0035005600a883b0f920a94416401f85e619044158458800b0564002401580d221ea002c52100720054002851b05ea31b415d82de800b008c00282f5003e1e1c28d80150062009c01685a50b0e00d416f86f908d6010c275858308e20b3a021c0430426134201ac537008e02e40374027804e2a9410482bb050a013a018c1e50046001428d801f006900562bf80310ae2158c00a40318b4a008c002851b0b0e160400f878705ea073c0188aa5009e083c142404785ea031c08684af1b0100b62d28023000a146c00f878705ea161c05d80b505ee291c6738563096206a41fc82c3191e15fc0238049005a04b2024c57f04261fdc19f80650fb9011e03b8bef0fed00e600f8023000a119201ac58700630b7c17a85a505c21be465982c507f2355c23540198b3224b426a8018805b014c683401f8a6e37a42b4400d8182031417885551a59002e2df84d909ea16842c38bf1003e002c2e585c919660bfc006840507fe0fec243814d015a0aca006c02f16422f2c0a6400b8b4216fc26c801f00ca13d45f8821d0a3a002c016802f001900b62df84d909ea2fc428e8405001b00343ae400b89b216fc27a858700160b0409f83fb1a39007e2d084d90b7e30a401784f5091214742ac8587003e0bfc2e585cd0aae00b414f8569048a09f41ee801c801b1684053800d05fe14342e5402f8b0e075a016c5bf0a361474536848909b230a42d0821d0b0e00b4082828718f204bc19a846a805b16fc2d08559048a1f6c13e81350039007e18282f305de2fc40ab814d08ca007c1ec84630ad1003639c84d0801700b4005800c805b14fc2ba85c10afe11ec2bd858116560afc1ff802d071e1f44122402d9642347414d400d8af615d42c0852b0fa22552005c71907b614fc2bf847b0b0215d42ac800d005a155c3d2851d0fb617042bd8241001609f4231898708fa0f740d484a91bd2060c6a5402d8fb615fc2bd85cb0a3217244a382f30772088a015c8211169009654d8b26804313745db401d843e0fa4113401b90aa0b5c459401991ee246c496825f1241005e2418b0880232cdc66184570b4600441eb85890e0a1f4400d85c10032091454b81cb003a046408a80610536005c01080be803b2e642c485a308ae1f2c02b85df09de0ccc2c5814e8033115c382801b003209f436e83af0f95006e2d1801107ae16242df853f0812177c20340198e0a2fdc04084570b4600441eb85890d3a090404981cb0af2005c0958115029d005e2c48031053612846954013970a091a008c011002e004c00c895106ae16ac1eb858903962a6c6588199050100666128951077216240fe835c802300640088457166e04c400985ab07ae16246168407023216fc3ed84ab0096075429140198022254422b8131002e2f046dc896d062a148c0c080308023115c09883d70a821f3c5e3833b0fb6004c2d583d7080610f402483151ade0f5c2c480110989005e009870f0262115c34b4013859215fc00980170a7e140412b895108ae00142958357004a0e7200bcb3700260a6414b85ab07ae162422b87cf0f96101c03085bf0519004e14c8297002e004c040801880270a5c00984c9016202f429c86d7193e2fa2009c017052e0a640098019803600c2009c01d052e0a6400c801312d9007600e8019053214fc0ef80258e12372c15c401d800a0a5c477801703e1004e1eb848d0a82004c1cd8a9b058100662c483ff002e1154201818b052e00642e0829718f5006616085410031005e14b801d00aa015c0288547002e16fc22a818b003100761eb8541013a15cc02982c0802f007400b83d7081216fc2a3828080370c544a8401985b6117a008c02b004a00b4291801102920f8c14c812718a60f3a008c0110266133c0168019005600942d58dad08760ee45c84011853200ac012802d07c600643d5858700420af2002c0051276169401780470d9e0044256865f1989004602380050072146c3f282f5127613cc00885250a76124c16381f48023004400acb5905bd00460028039008e13cc032893b0d9e00bc02f851b0fca0bd42d2858703c60384290856309d616e42e58d5f006a077c667801b0d3635446c483fd0a3e15dc6e982ab009a00540084047805e001402c832500e200e403580470b0e13b46af844b0ad101660358047005e001429b85a50b0e0b3c036856509da171c02c849307ae2c3c33c406d80d60b3c01c8005005e011c3f2893b04da360c609803514d62544249406b8b4a24ec01c805f0fca01ac036806f83c20b7a036c039005e16940988cc512760014023837500e21f9402f806b09da01cc048806d00dd) (q (ReplayFast.packedGroup 5 0x9943938b99152d000e00a8719001e13fc00b801905fe002c0f381e90006110c0338d7d04fa0bcc178846307ba00ec21b4003801e13fc00287a90032005c00784ff0a7e002c0fb82ff0012000c08480128007003c00483030b6a1b3433b8003000e00fc1e0801b12de230416b88628013000c0078017003213fc005853f03ee0bfc00a8007043a002405384ed005d00260088019002e0bcc38c84ff001216441ef86e307b2118a004c0070816003c27f8525003209f400585b50d9a000c3b38011000e124c33b853f03ee09bc5b983290d7615141ca808700110046001800f09fe1494003849306f61c6400b80190016005410e82f10a7e07dc17f82f3045216b42328bd514fe2aec51f8aa91582032c0e185068007003c00b801909fe0014005853f03ee0bfc00a87190a4a001c01e897f002208743b9876d0782000c0538401034d002e00784ff0032002c29f85ad000a29b2005c00f00ca0c0c27f827d0a4a001400389870016203200cc017001e13fc292853f0032019454f8247071e008200cccdb0b5a1c6400784ff03ce005c29f803703120bcc1788015000a2edc48680c7007614ac2ab8cd6802f0c1c00b84ff04fa09dc00a85cd001e1c6429f83dd0102021c14f87db09e60e543994017802a1c6400784ff04de172c2a280050f52224435d4015801e13fc00285a11019004e4bc814c801f004c3ab800f05e60054379820b0b7606942b785cc802b004c00782f30e321d5c6f0858f060e09bc00a800703da306400e88ed0c2216cc36686d30d12177429385a10cc2172c24a85450ac21cb2007c7570de6003c00985ad004a0c1c60c8463199634342e6400f802a1d5c0098025002e02e400c809f001e086c42b87a9078221a200ec23905b5006600982f10eae001c1c28491091e00640c2801d05fe0b6c217875306ee08ec46182d710d100762df8a9716ae091a00cc013000e0e142488d7f19620b6a00bc01308c6116c04a80e500260c240038113028a01d416d88cb0315005600980070e5200541b386fb094e118c1908306802b004c394800703da005c00a82f10e361bec04b86e4802b16b400981ed002e00542458729060e0a0c16c401789161ca4179830705060a1a00ac86f0e521bec25385c7018e025c17340138eae0812003c0070b0e004c55e8cda802714f42788064801b14fc3d2872709bd0016002800d0a420b32006c00d0b0e005c316864118fa09fc17880270b46007c4aa8a97176207a40f384ed0e4e04ec03183e700b6053c662810300890036320827f004614fc0068015002213a400984b500520c1a009c641002a13a400880230b0e31f413f853f0926) (ReplayFast.packedGroup 2 0x10afa163400140019986000c15f800309a213dc13482cb03f20002001c75719b6000c27f80410b8a330c002802b05ae3532001c0411aba000c2c3853f1a8e001c6ae400380060b7a003c761000713fc00780030f5e336a001c003001e13fc0068003002a003c27f852503ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20398 : (runProg 6 (evenMask 217) (s20398,get4 s20398 0) p20398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h76 h80 h84 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5208 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,Z6462,Z943,Z943⟩,Z2175,Z3386⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5401 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,Z7003,Z1224,Z1224⟩,(R u126 Z2380 126),Z3726⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1653 u80 80) u94 94),(R Z2637 u52 52),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z687,Z6054,Z687,Z687⟩,Z1931,(R u121 Z2963 121),(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),Z6626,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2217,Z3470⟩,⟨⟨Z294,Z5476,Z294,Z294⟩,⟨Z1341,(R Z7097 u28 28),Z1341,Z1341⟩,(R u127 Z2430 127),Z3780⟩,⟨⟨(R Z515 u12 12),(R (R Z5691 u36 36) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u65 Z1701 65),(R u116 Z2703 116),(R Z4372 u93 93)⟩,⟨⟨(R u71 Z742 71),Z6138,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u40 (R u7 Z1981 7) 40),(R u127 (R u121 Z3055 121) 127),(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5334 u90 90) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u94 94),(R Z6847 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2241,Z3570⟩,⟨⟨(R u71 Z330 71),(R Z5532 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,(R (R Z7449 u28 28) u80 80),Z1392,Z1392⟩,(R u40 Z2472 40),Z3833⟩,⟨⟨(R u76 Z581 76),Z5772,(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z1759 u100 100),(R u126 Z2818 126),Z4524⟩,⟨⟨(R u1 Z821 1),Z6238,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u40 Z2044 40),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z6926,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u76 Z2284 76),Z3661⟩,⟨⟨(R u71 Z363 71),(R (R Z5592 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7591 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u121 Z2548 121),(R Z4060 u90 90)⟩,⟨⟨Z623,Z5978,Z623,Z623⟩,(R Z1816 u100 100),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4939 u90 90)⟩,⟨⟨Z879,(R Z6346 u80 80),Z879,Z879⟩,(R u121 Z2123 121),Z3339,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5227 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z6534 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2185,Z3417⟩,⟨⟨Z247,(R Z5421 u93 93),Z247,Z247⟩,⟨(R Z1233 u84 84),Z7056,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u126 Z2388 126),Z3735⟩,⟨⟨Z440,(R (R Z5673 u36 36) u100 100),Z440,Z440⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u116 Z2644 116),(R Z4272 u90 90)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6078,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1957,(R u126 (R u121 Z2997 121) 126),(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5316 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z6716 u80 80),Z1076,Z1076⟩,Z2224,Z3489⟩,⟨⟨(R u7 Z306 7),(R Z5511 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R Z7253 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u127 Z2437 127),Z3789⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1712,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z4392 u93 93)⟩,⟨⟨(R u71 Z749 71),Z6170,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1990 7),(R u121 Z3059 121),Z5015⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z6891 u28 28),Z1129,Z1129⟩,Z2248,Z3620⟩,⟨⟨Z334,(R Z5548 u93 93),Z334,Z334⟩,⟨(R u76 Z1430 76),Z7508,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3854⟩,⟨⟨(R u76 Z588 76),Z5809,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1763,Z2829,Z4700⟩,⟨⟨(R u65 Z845 65),Z6258,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u40 (R Z2055 u36 36) 40),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5367 u90 90),Z141,Z141⟩,⟨(R u71 Z1172 71),(R (R Z6936 u28 28) u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2310,Z3689⟩,⟨⟨(R u1 Z389 1),(R (R Z5596 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z7606,Z1553,Z1553⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4080⟩,⟨⟨(R Z649 u93 93),Z5998,(R Z649 u93 93),(R Z649 u93 93)⟩,Z1893,(R u57 Z2940 57),(R Z4943 u90 90)⟩,⟨⟨Z909,Z6370,Z909,Z909⟩,Z2131,Z3355,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5231 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z6554 u28 28),Z973,Z973⟩,Z2189,Z3427⟩,⟨⟨Z284,(R (R Z5445 u36 36) u100 100),Z284,Z284⟩,⟨(R u57 Z1244 57),Z7062,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2394 126),Z3753⟩,⟨⟨(R Z462 u12 12),(R (R Z5678 u36 36) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u1 Z1672 1),(R u116 Z2649 116),(R Z4296 u90 90)⟩,⟨⟨(R u7 Z710 7),Z6102,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1969,(R u57 Z3022 57),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5324 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z6796 u28 28),Z1088,Z1088⟩,Z2232,Z3505⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,(R (R Z7297 u28 28) u80 80),Z1375,Z1375⟩,(R u127 Z2443 127),Z3805⟩,⟨⟨(R u76 Z529 76),Z5717,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1736 u36 36),(R (R Z2740 u54 54) u61 61),(R (R Z4423 u36 36) u100 100)⟩,⟨⟨(R Z779 u12 12),Z6186,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1996 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5027⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z6895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2268 u12 12) u36 36),Z3637⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5566 u93 93),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u30 Z1455 30),(R Z7530 u28 28),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5841,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R Z1788 u36 36),(R u127 Z2856 127),(R Z4904 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6302 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u57 Z2089 57),Z3317,(R (R Z5104 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5375 u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1191,Z6955,Z1191,Z1191⟩,Z2322,Z3694⟩,⟨⟨(R u1 Z398 1),(R (R Z5653 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1588 127),(R Z7742 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u116 Z2599 116),(R Z4124 u84 84)⟩,⟨⟨Z654,Z6018,Z654,Z654⟩,Z1919,(R u121 Z2951 121),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6390,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2157 u46 46) u58 58),Z3373,(R (R Z5194 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5251 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z6598,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2204,Z3445⟩,⟨⟨Z289,(R (R (R Z5450 u36 36) u100 100) u117 117),Z289,Z289⟩,⟨(R u121 Z1277 121),(R (R Z7072 u28 28) u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2422 u63 63),Z3763⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5683 u36 36) u100 100) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u65 Z1694 65),Z2665,(R Z4316 u93 93)⟩,⟨⟨(R u7 Z719 7),Z6118,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1974 u104 104),(R u127 (R u121 Z3045 121) 127),(R (R Z4994 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5330 u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z6829 u28 28),Z1114,Z1114⟩,Z2237,Z3519⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,(R Z7322 u28 28),Z1388,Z1388⟩,Z2454,Z3824⟩,⟨⟨(R u76 Z574 76),Z5754,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1755,(R u126 Z2812 126),(R (R Z4484 u36 36) u100 100)⟩,⟨⟨(R Z784 u12 12),Z6206,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u71 Z2021 71),(R Z3120 u128 128),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5357 u36 36) u90 90) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z6920,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2274,Z3645⟩,⟨⟨(R u7 Z342 7),(R (R Z5588 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7584,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨Z599,Z5962,Z599,Z599⟩,Z1808,(R u127 Z2869 127),(R Z4923 u93 93)⟩,⟨⟨Z864,(R Z6318 u80 80),Z864,Z864⟩,(R u121 Z2115 121),Z3326,(R (R (R Z5130 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5383 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,Z6988,Z1212,Z1212⟩,(R Z2342 u125 125),Z3712⟩,⟨⟨(R u65 Z421 65),(R (R Z5663 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1600 u93 93),Z2625,(R Z4192 u90 90)⟩,⟨⟨(R u30 Z664 30),Z6038,(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1923 u117 117),(R u121 Z2956 121),Z4961⟩,⟨⟨Z926,Z6418,Z926,Z926⟩,Z2164,Z3380,(R Z5200 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,Z6478,Z958,Z958⟩,Z2177,Z3390⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5410 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,Z7037,Z1228,Z1228⟩,(R u126 Z2382 126),Z3727⟩,⟨⟨(R u65 Z430 65),(R (R Z5669 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1654 u94 94) u128 128),(R u116 Z2640 116),(R Z4264 u90 90)⟩,⟨⟨Z696,(R Z6062 u28 28),Z696,Z696⟩,(R u40 Z1937 40),(R (R u121 Z2964 121) u125 125),(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6650,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2220,Z3471⟩,⟨⟨Z295,Z5479,Z295,Z295⟩,⟨Z1358,Z7146,Z1358,Z1358⟩,(R u127 Z2433 127),Z3782⟩,⟨⟨(R Z517 u12 12),(R (R Z5693 u36 36) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,(R u65 Z1703 65),(R u116 (R Z2713 u100 100) 116),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R u71 Z745 71),Z6146,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u40 (R u7 Z1984 7) 40),(R u127 (R u121 Z3056 121) 127),(R (R Z5000 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z6887,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2242,Z3572⟩,⟨⟨(R u71 Z331 71),(R Z5536 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,(R Z7491 u28 28),Z1393,Z1393⟩,Z2481,Z3835⟩,⟨⟨(R u76 Z582 76),Z5777,(R u76 Z582 76),(R u76 Z582 76)⟩,(R Z1760 u100 100),(R Z2821 u117 117),Z4548⟩,⟨⟨(R u1 Z823 1),Z6242,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u40 (R Z2052 u36 36) 40),(R u127 Z3255 127),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5363 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z6932 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2287 76),Z3663⟩,⟨⟨(R u71 Z366 71),(R (R Z5593 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7593 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2560,Z4064⟩,⟨⟨Z629,Z5982,Z629,Z629⟩,Z1817,(R u116 Z2911 116),(R (R (R Z4940 u36 36) u90 90) u100 100)⟩,⟨⟨Z882,Z6354,Z882,Z882⟩,(R u121 Z2125 121),Z3351,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5228 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z6538 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2186,Z3422⟩,⟨⟨Z268,(R Z5424 u93 93),Z268,Z268⟩,⟨Z1235,(R Z7058 u28 28),Z1235,Z1235⟩,(R u126 Z2390 126),Z3737⟩,⟨⟨Z459,(R (R Z5674 u36 36) u100 100),Z459,Z459⟩,Z1659,(R u116 Z2645 116),(R Z4276 u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6086,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z1959,Z3018,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5317 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6732,Z1077,Z1077⟩,Z2226,Z3498⟩,⟨⟨(R u7 Z314 7),(R Z5519 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1368,(R Z7293 u80 80),Z1368,Z1368⟩,Z2438,Z3792⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,Z1729,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z4396 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z6174 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1992 7),(R u121 Z3060 121),Z5018⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5342 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z6892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2254,Z3632⟩,⟨⟨(R u7 Z335 7),(R Z5549 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1439 76),(R Z7512 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3858⟩,⟨⟨(R u76 Z592 76),Z5818,(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1764 u100 100),Z2832,Z4704⟩,⟨⟨(R u65 Z847 65),Z6278,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u40 (R Z2056 u36 36) 40),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5368 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1174 71),(R Z6937 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2316 u46 46) u61 61),Z3690⟩,⟨⟨(R u1 Z392 1),Z5608,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,(R Z7633 u28 28),Z1558,Z1558⟩,(R u116 Z2589 116),Z4100⟩,⟨⟨(R Z651 u93 93),Z6002,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1894,(R u57 Z2945 57),(R Z4944 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6374,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2136,Z3357,(R (R Z5174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5232 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R Z6558 u28 28),Z976,Z976⟩,Z2194,Z3430⟩,⟨⟨Z285,(R (R Z5446 u36 36) u100 100),Z285,Z285⟩,⟨(R u57 Z1248 57),(R Z7068 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2396,Z3754⟩,⟨⟨(R u76 Z467 76),(R (R Z5680 u36 36) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u1 Z1674 1),Z2651,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6106,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1971 u104 104),(R u57 Z3032 57),(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5327 u90 90) u93 93),Z35,Z35⟩,⟨Z1103,Z6802,Z1103,Z1103⟩,Z2233,Z3509⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1378,(R Z7298 u80 80),Z1378,Z1378⟩,(R u127 Z2444 127),Z3806⟩,⟨⟨Z535,Z5727,Z535,Z535⟩,Z1743,(R (R Z2741 u54 54) u61 61),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R Z780 u12 12),(R Z6194 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2016 71),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5036⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5354 u36 36) u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z6901,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2269,Z3641⟩,⟨⟨(R u7 Z339 7),(R Z5574 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z7568 u28 28),Z1461,Z1461⟩,(R u57 Z2512 57),Z3862⟩,⟨⟨(R u76 Z596 76),(R Z5857 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1789 u36 36),(R u127 Z2859 127),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6306 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2095 57),Z3318,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5376 u90 90),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1200,(R Z6961 u28 28),Z1200,Z1200⟩,Z2323,Z3696⟩,⟨⟨(R u1 Z402 1),(R (R Z5655 u36 36) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u127 Z1589 127),(R u116 Z2602 116),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z657,Z6026,Z657,Z657⟩,(R Z1920 u117 117),(R u121 Z2952 121),(R Z4949 u90 90)⟩,⟨⟨(R Z915 u90 90),Z6398,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R Z2159 u46 46) u58 58),Z3375,(R (R (R Z5196 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6602,Z1023,Z1023⟩,Z2207,Z3446⟩,⟨⟨Z290,(R (R Z5452 u36 36) u100 100),Z290,Z290⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7073 u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2423,Z3775⟩,⟨⟨(R Z491 u90 90),(R (R Z5685 u36 36) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1695 65),(R u116 Z2693 116),Z4352⟩,⟨⟨(R u7 Z720 7),Z6122,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1975,(R u121 Z3046 121),(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5331 u90 90) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,Z6835,Z1118,Z1118⟩,Z2238,Z3524⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,(R Z7358 u28 28),Z1389,Z1389⟩,(R u40 Z2459 40),Z3828⟩,⟨⟨(R u76 Z575 76),Z5755,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1756,(R u126 Z2813 126),(R (R Z4485 u36 36) u100 100)⟩,⟨⟨Z811,Z6218,Z811,Z811⟩,(R u71 Z2022 71),(R u126 Z3204 126),(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6922 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u76 Z2275 76),Z3647⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5589 u36 36) u100 100),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7588 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u121 Z2541 121),Z3868⟩,⟨⟨Z609,Z5966,Z609,Z609⟩,(R Z1813 u100 100),(R Z2874 u117 117),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨Z873,(R Z6326 u80 80),Z873,Z873⟩,(R u121 Z2117 121),Z3328,(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5385 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,(R Z6993 u28 28),Z1217,Z1217⟩,(R Z2344 u125 125),Z3713⟩,⟨⟨(R u65 Z422 65),(R (R Z5664 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1606,Z2630,(R Z4200 u93 93)⟩,⟨⟨(R u30 Z666 30),(R Z6042 u80 80),(R u30 Z666 30),(R u30 Z666 30)⟩,Z1924,(R u121 Z2957 121),(R Z4966 u93 93)⟩,⟨⟨Z938,Z6434,Z938,Z938⟩,Z2167,Z3382,(R Z5201 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5224 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z6490,Z961,Z961⟩,Z2180,Z3413⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),Z7054,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 Z2384 126),Z3729⟩,⟨⟨(R u65 Z431 65),(R (R Z5670 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u116 Z2642 116),(R (R (R Z4266 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6070,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R u121 Z2992 121) 126),(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5313 u90 90) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6713,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2222,Z3472⟩,⟨⟨Z296,Z5501,Z296,Z296⟩,⟨(R Z1363 u28 28),(R Z7173 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2434,Z3784⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5694 u36 36) u100 100) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u65 Z1704 65),(R u116 (R Z2714 u84 84) 116),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R u71 Z746 71),Z6154,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u40 (R u7 Z1986 7) 40),(R u127 (R u121 Z3057 121) 127),Z5012⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5337 u90 90) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),Z6888,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2243,Z3579⟩,⟨⟨(R u71 Z332 71),(R Z5546 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1426 76),Z7497,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2501 u104 104) u128 128),Z3837⟩,⟨⟨(R u76 Z586 76),Z5796,(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1761 u100 100),Z2825,Z4564⟩,⟨⟨(R u65 Z840 65),Z6246,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u40 (R Z2053 u36 36) 40),(R u127 Z3256 127),(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5365 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6933 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2289 u100 100),Z3665⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5594 u36 36) u100 100) u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7594 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4068 u93 93)⟩,⟨⟨(R Z646 u93 93),(R Z5990 u28 28),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1871,(R (R Z2928 u104 104) u128 128),(R Z4941 u90 90)⟩,⟨⟨Z885,(R Z6362 u28 28),Z885,Z885⟩,(R u121 Z2126 121),Z3352,(R Z5158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5229 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z6542 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2187,Z3424⟩,⟨⟨Z269,(R Z5428 u93 93),Z269,Z269⟩,⟨(R u57 Z1239 57),Z7059,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2391 126),Z3738⟩,⟨⟨Z460,(R (R (R Z5676 u36 36) u100 100) u117 117),Z460,Z460⟩,(R u1 Z1663 1),(R u116 Z2646 116),(R Z4284 u90 90)⟩,⟨⟨Z705,Z6090,Z705,Z705⟩,Z1960,(R u57 Z3020 57),(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5318 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z6733 u80 80),Z1079,Z1079⟩,Z2228,Z3501⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,(R Z7294 u80 80),Z1372,Z1372⟩,(R u127 Z2439 127),Z3801⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1734 u36 36),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z4416 u93 93)⟩,⟨⟨(R Z754 u80 80),Z6178,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u7 Z1993 7),Z3071,Z5019⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5350 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z6893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2264 u12 12) u36 36),Z3633⟩,⟨⟨(R u7 Z336 7),(R Z5554 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7518,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3859⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5819 u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1765,(R Z2846 u63 63),(R Z4712 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z6294 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2083,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5370 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1175 71),(R Z6939 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2318 u46 46) u61 61),Z3691⟩,⟨⟨(R u1 Z395 1),Z5618,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1564,Z7639,Z1564,Z1564⟩,(R u116 Z2590 116),(R Z4108 u117 117)⟩,⟨⟨Z652,Z6006,Z652,Z652⟩,Z1895,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4945 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6378,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2145,Z3359,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5235 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z6566 u28 28),Z982,Z982⟩,Z2196,Z3441⟩,⟨⟨Z287,(R (R Z5447 u36 36) u100 100),Z287,Z287⟩,⟨(R u57 Z1250 57),(R Z7069 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2401,Z3756⟩,⟨⟨(R u76 Z470 76),(R (R Z5681 u36 36) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u65 Z1689 65),Z2656,(R Z4304 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z6110 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1972 u104 104),(R u57 Z3033 57),(R (R Z4991 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z6808 u28 28),Z1105,Z1105⟩,Z2234,Z3512⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1379,(R Z7300 u80 80),Z1379,Z1379⟩,(R u127 Z2446 127),Z3818⟩,⟨⟨Z538,(R Z5728 u117 117),Z538,Z538⟩,Z1744,(R (R Z2744 u54 54) u61 61),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨Z782,Z6198,Z782,Z782⟩,(R u71 Z2018 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5040⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5355 u36 36) u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z6918,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2271,Z3642⟩,⟨⟨(R u7 Z340 7),(R Z5579 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z7570,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u57 Z2518 57),Z3863⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5954,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R Z1790 u36 36),(R u127 Z2860 127),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z6310 u28 28) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2099 57),Z3319,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5379 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1207,(R Z6972 u28 28),Z1207,Z1207⟩,Z2334,Z3707⟩,⟨⟨(R u65 Z415 65),(R (R Z5656 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u127 Z1597 127),Z2611,(R Z4180 u84 84)⟩,⟨⟨(R u30 Z658 30),Z6030,(R u30 Z658 30),(R u30 Z658 30)⟩,(R Z1921 u117 117),(R u121 Z2953 121),(R Z4950 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6402,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2161 u46 46) u58 58),Z3376,(R Z5197 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5256 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z6614,Z1044,Z1044⟩,Z2209,Z3449⟩,⟨⟨Z292,Z5466,Z292,Z292⟩,⟨(R u30 Z1305 30),(R Z7075 u80 80),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2425 u63 63),Z3776⟩,⟨⟨Z493,(R (R Z5687 u36 36) u100 100),Z493,Z493⟩,(R u65 Z1698 65),(R u116 Z2694 116),Z4360⟩,⟨⟨(R u7 Z722 7),(R Z6130 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1976 u104 104),(R u121 Z3047 121),(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5332 u90 90) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z6841 u28 28),Z1121,Z1121⟩,Z2239,Z3525⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z7384,Z1390,Z1390⟩,Z2461,Z3829⟩,⟨⟨(R u76 Z576 76),Z5768,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1757,(R u126 Z2815 126),(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨(R u1 Z814 1),Z6230,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),(R u126 Z3205 126),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z6923,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u76 Z2278 76),Z3649⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5590 u36 36) u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z7589 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨Z620,(R Z5970 u80 80),Z620,Z620⟩,(R Z1814 u100 100),Z2878,Z4935⟩,⟨⟨Z875,(R Z6334 u80 80),Z875,Z875⟩,(R u121 Z2119 121),Z3335,(R (R (R Z5136 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5388 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z6995 u28 28),Z1222,Z1222⟩,(R Z2347 u125 125),Z3722⟩,⟨⟨(R u65 Z424 65),(R (R Z5665 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1614,Z2632,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u30 Z669 30),Z6046,(R u30 Z669 30),(R u30 Z669 30)⟩,(R u40 Z1925 40),(R u121 Z2961 121),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨⟨Z940,Z6446,Z940,Z940⟩,Z2171,Z3384,(R Z5202 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5225 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z6502,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2183,Z3415⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5420 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1231 u84 84),Z7055,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u126 Z2386 126),Z3733⟩,⟨⟨Z436,(R (R Z5672 u36 36) u100 100),Z436,Z436⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u116 Z2643 116),(R (R (R Z4268 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6074,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1955,(R u126 (R u121 Z2996 121) 126),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5315 u36 36) u90 90) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6715,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2223,Z3475⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),(R Z7217 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2435 127),Z3786⟩,⟨⟨(R u76 Z520 76),(R (R Z5696 u36 36) u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1706,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z4384 u93 93)⟩,⟨⟨(R u71 Z748 71),Z6166,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u40 (R u7 Z1987 7) 40),(R u121 Z3058 121),Z5014⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5338 u90 90) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),Z6889,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2245,Z3613⟩,⟨⟨(R u71 Z333 71),(R (R Z5547 u93 93) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1427,(R Z7502 u28 28),Z1427,Z1427⟩,(R (R Z2503 u80 80) u128 128),Z3840⟩,⟨⟨(R u76 Z587 76),Z5804,(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1762 u100 100),Z2826,Z4584⟩,⟨⟨(R u65 Z843 65),(R Z6254 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u40 Z2054 40),(R u127 Z3257 127),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5366 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6934 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2295,Z3672⟩,⟨⟨Z387,(R (R Z5595 u36 36) u100 100),Z387,Z387⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7596 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4076 u36 36) u100 100)⟩,⟨⟨Z647,Z5994,Z647,Z647⟩,Z1879,(R u57 Z2939 57),(R Z4942 u90 90)⟩,⟨⟨Z897,Z6366,Z897,Z897⟩,(R u121 Z2128 121),Z3353,(R Z5165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5230 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z6546 u28 28),Z971,Z971⟩,Z2188,Z3425⟩,⟨⟨Z270,(R (R Z5444 u36 36) u100 100),Z270,Z270⟩,⟨(R u57 Z1242 57),Z7061,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2393 126),Z3750⟩,⟨⟨(R Z461 u12 12),(R (R Z5677 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u1 Z1666 1),(R u116 Z2647 116),(R Z4288 u90 90)⟩,⟨⟨(R u7 Z707 7),Z6098,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1968,(R u57 Z3021 57),(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5320 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z6764 u80 80),Z1082,Z1082⟩,Z2230,Z3503⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,(R Z7295 u80 80),Z1373,Z1373⟩,(R u127 Z2441 127),Z3803⟩,⟨⟨(R u76 Z526 76),(R (R Z5705 u36 36) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1735 u36 36),Z2735,(R (R Z4421 u36 36) u100 100)⟩,⟨⟨Z768,Z6182,Z768,Z768⟩,(R u7 Z1995 7),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5022⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z6894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2267 u12 12) u36 36),Z3635⟩,⟨⟨(R u7 Z337 7),(R Z5563 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1450 30),(R Z7524 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2507,Z3860⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5825,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R Z1787 u36 36),(R Z2850 u63 63),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z6298 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 Z2086 57),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5373 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1182,(R Z6940 u80 80),Z1182,Z1182⟩,(R (R Z2320 u46 46) u61 61),Z3692⟩,⟨⟨(R u1 Z396 1),Z5623,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u127 Z1586 127),Z7674,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2596,Z4116⟩,⟨⟨Z653,Z6014,Z653,Z653⟩,Z1897,(R u121 Z2949 121),(R Z4946 u90 90)⟩,⟨⟨(R Z913 u84 84),Z6386,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2151,Z3372,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5248 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z6586,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2198,Z3443⟩,⟨⟨Z288,(R (R Z5448 u36 36) u100 100),Z288,Z288⟩,⟨(R u121 Z1276 121),(R Z7070 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,Z3757⟩,⟨⟨(R u76 Z479 76),(R (R Z5682 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1692 65),Z2658,(R Z4308 u90 90)⟩,⟨⟨(R u7 Z716 7),Z6114,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1973 u104 104),(R u57 Z3034 57),(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5329 u90 90) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z6814,Z1108,Z1108⟩,Z2236,Z3517⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1386,(R Z7301 u80 80),Z1386,Z1386⟩,Z2449,Z3823⟩,⟨⟨Z545,Z5740,Z545,Z545⟩,Z1746,(R u126 Z2809 126),(R (R Z4477 u36 36) u100 100)⟩,⟨⟨(R Z783 u12 12),Z6202,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u71 Z2019 71),(R u116 Z3105 116),Z5045⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5356 u36 36) u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z6919,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u76 Z2272 76),Z3644⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5587 u36 36) u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7578 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u57 Z2522 57),Z3864⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5958,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z1805,(R u127 Z2868 127),(R Z4921 u90 90)⟩,⟨⟨Z859,(R Z6314 u80 80),Z859,Z859⟩,(R u121 Z2112 121),Z3324,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5380 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1210,Z6978,Z1210,Z1210⟩,Z2336,Z3708⟩,⟨⟨(R u65 Z418 65),(R (R Z5661 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u127 Z1598 127),Z2613,(R Z4184 u84 84)⟩,⟨⟨Z663,Z6034,Z663,Z663⟩,(R Z1922 u117 117),(R u121 Z2955 121),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨Z917,(R Z6410 u28 28),Z917,Z917⟩,(R (R Z2162 u46 46) u58 58),Z3378,(R Z5198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,Z6618,Z1046,Z1046⟩,Z2212,Z3469⟩,⟨⟨Z293,Z5475,Z293,Z293⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7076 u80 80),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2428,Z3778⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u65 Z1700 65),(R u116 Z2697 116),Z4364⟩,⟨⟨(R u7 Z723 7),Z6134,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1977,(R u121 Z3048 121),(R (R (R Z4998 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5333 u90 90) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),(R Z6844 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2240,Z3550⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R (R Z7413 u28 28) u80 80),Z1391,Z1391⟩,(R u40 Z2463 40),Z3830⟩,⟨⟨(R u76 Z580 76),Z5769,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1758,(R u126 Z2816 126),(R (R Z4508 u36 36) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6234 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u40 Z2038 40),(R u126 Z3207 126),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z6925,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2281 76),Z3651⟩,⟨⟨(R u71 Z361 71),(R (R Z5591 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7590 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u121 Z2547 121),Z3881⟩,⟨⟨Z621,Z5974,Z621,Z621⟩,(R Z1815 u100 100),(R u40 Z2888 40),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z877,(R Z6338 u80 80),Z877,Z877⟩,(R u121 Z2121 121),Z3337,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5394 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z6997 u28 28),Z1223,Z1223⟩,(R u126 Z2377 126),Z3725⟩,⟨⟨(R u65 Z427 65),(R (R Z5666 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1637,(R Z2635 u52 52),(R Z4256 u90 90)⟩,⟨⟨Z683,Z6050,Z683,Z683⟩,(R u40 Z1928 40),(R u121 Z2962 121),(R Z4968 u93 93)⟩,⟨⟨Z941,(R Z6454 u28 28),Z941,Z941⟩,Z2173,Z3385,(R Z5205 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20398 ok20398)
