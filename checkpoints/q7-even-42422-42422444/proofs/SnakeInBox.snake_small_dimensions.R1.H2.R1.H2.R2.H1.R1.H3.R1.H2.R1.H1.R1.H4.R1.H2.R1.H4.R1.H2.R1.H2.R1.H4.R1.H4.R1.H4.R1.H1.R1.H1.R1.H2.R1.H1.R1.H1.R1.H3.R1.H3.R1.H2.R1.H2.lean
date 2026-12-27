import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s27716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963882476215304216) (lf 90117) (lf 90117)) (node (lf 1071961176731369638) (lf 1080980466318344250) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076770979996205891734) (lf 972865488697360416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303889133760)) (node (node (lf 253963) (lf 85768349892636) (lf 253963) (lf 253963)) (node (lf 35738356244535) (lf 954873078608461896) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 101164196724744) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 18143888236557) (lf 8486322023603420708908) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 126458065109076) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801067) (lf 693631314737446924) (lf 61030076801067) (lf 61030076801067)) (lf 3457381)) (node (node (lf 15369281699) (lf 126455380754476) (lf 15369281699) (lf 15369281699)) (node (lf 12249124504285601153092) (lf 972852294557827080) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 974899) (lf 7453250305681208459296) (lf 974899) (lf 974899)) (lf 15301640199))) (node (node (node (lf 4630585349) (lf 1026938369496236056) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 16643981370) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1130507971215212582) (lf 53332287332377) (lf 53332287332377)) (lf 3178765)) (node (node (lf 12013723795) (lf 8855301932278463594524) (lf 12013723795) (lf 12013723795)) (node (lf 141300197695665) (lf 8855491107652069310536) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 7969741112153366380552) (lf 15504007331) (lf 15504007331)) (lf 3473729)) (node (node (lf 120957017759898) (lf 7527136367765052981292) (lf 120957017759898) (lf 120957017759898)) (node (lf 127008023060679) (lf 131955757547606) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742765) (lf 7453340366678639755276) (lf 7315742765) (lf 7315742765)) (lf 3441009)) (node (node (lf 162730942447652) (lf 900819987475267638) (lf 162730942447652) (lf 162730942447652)) (node (lf 6375989319) (lf 909804098395127820) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7969759141945038684196) (lf 1728691) (lf 1728691)) (lf 85768349646872))) (node (node (node (lf 1677860873) (lf 15435874328) (lf 1677860873) (lf 1677860873)) (node (lf 11437512784544503578646) (lf 112163071557696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221012) (lf 101166881873968) (lf 136354006221012) (lf 136354006221012)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 7896161312436369653788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 1080976068271931468) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 855758702299824136) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 53328528793625) (lf 7822338316140471222316) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564270279) (lf 1117024657037197408) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 882793492458504212) (lf 15906480301) (lf 15906480301)) (lf 3375485)) (node (node (lf 24741897609229) (lf 12214550582) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 138004682096660) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 1071957877524906022) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1080958476085461016))) (node (node (node (lf 81000833945388945089052676) (lf 8633850931400998748188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622839) (lf 1116998268757999680) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 138001863393348) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 10330573011789929414664) (lf 9150611967044938924060) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 55530505150469) (lf 8855401042256591503444) (lf 55530505150469) (lf 55530505150469)) (node (lf 16711999717) (lf 909804095509004300) (lf 16711999717) (lf 16711999717)) (lf 3359067)) (node (node (lf 2886000675) (lf 117659287601196) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 137999045009434) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662171696) (lf 828753600967917590) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 11543085067)) (node (node (lf 130304007577741) (lf 1026926274868150330) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 1130500273828397082) (lf 1761367) (lf 1761367)) (node (lf 1007725) (lf 1071957878195994672) (lf 1007725) (lf 1007725)) (lf 105559156588568)))) (node (node (node (node (lf 548883) (lf 1117004865827602456) (lf 548883) (lf 548883)) (node (lf 7583703085) (lf 126450683035706) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348821) (lf 1130494776941264932) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 1140957193) (lf 1080949679992553500) (lf 1140957193) (lf 1140957193)) (node (lf 1432179320012849182) (lf 963880277460566088) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1585320401457315872) (lf 6493929528659879837704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473719)) (node (node (lf 18143888187405) (lf 864785690750566444) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 131955623329876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288167125515646877738) (lf 7969714092754625363980) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424615)) (node (node (lf 15369281669) (lf 131952938975276) (lf 15369281669) (lf 15369281669)) (node (lf 14832738507) (lf 137998104690700) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 7969786161343779700768) (lf 811059) (lf 811059)) (lf 16107044875))) (node (node (node (lf 9463472261) (lf 6443188248) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 8486403099391829803072) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1130522264866586662) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 945853788618670227) (lf 7896107269240841109532) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1153027620231119024) (lf 7896161338824648720460) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 2214846491) (lf 8412580083304722071596) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575462789314) (lf 1053968763756265562) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693645) (lf 1071933684510867468) (lf 7315693645) (lf 7315693645)) (lf 3359091)) (node (node (lf 1400875) (lf 918834385984782390) (lf 1400875) (lf 1400875)) (node (lf 16107798728) (lf 1130534357749841932) (lf 16107798728) (lf 16107798728)) (node (lf 958549) (lf 972878685588357156) (lf 958549) (lf 958549)) (lf 1080949679992307736))) (node (node (node (lf 13422895236) (lf 16107044888) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957911) (lf 8634031095177303195712) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 1130512369932877872) (lf 52233044189211) (lf 52233044189211)) (lf 3522841)) (node (node (lf 117659959222418) (lf 9150539909450900865052) (lf 117659959222418) (lf 117659959222418)) (node (lf 14161633475) (lf 8634103159368411021388) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 8781623031379431981064) (lf 16040911075) (lf 16040911075)) (lf 3457357)) (node (node (lf 35736342700049) (lf 8486421102795223040044) (lf 35736342700049) (lf 35736342700049)) (node (lf 119310502125705) (lf 8855491123045232099428) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856897103) (lf 855775192826560532) (lf 62129856897103) (lf 62129856897103)) (lf 3473789)) (node (node (lf 33538393350157) (lf 12214599734) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995625029) (lf 1130494776001740822) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 7969876236634862157862) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026920777309929496))) (node (node (node (lf 95118293049477) (lf 819740897981153308) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1130522267282505802) (lf 6241755165) (lf 6241755165)) (lf 3424553)) (node (node (lf 32437673631771) (lf 8855491083462813499420) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111478853827) (lf 1026937269984690260) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711999689) (lf 6051207673089068548108) (lf 16711999689) (lf 16711999689)) (lf 3277151)) (node (node (lf 12013838499) (lf 1026915279752134700) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130485978969063432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194289) (lf 7969786155846221561878) (lf 16175194289) (lf 16175194289)) (lf 12214255627)) (node (node (lf 1062944631225090188) (lf 1116998268757737530) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 1130512368456482842) (lf 52232641372183) (lf 52232641372183)) (node (lf 892989) (lf 7969876242132420296752) (lf 892989) (lf 892989)) (lf 1080969471201902616)))) (node (node (node (node (lf 1335429) (lf 1026937269984591896) (lf 1335429) (lf 1335429)) (node (lf 7583703057) (lf 128649974775866) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348809) (lf 1130507971080994852) (lf 53332287348809) (lf 53332287348809)) (lf 3449251)) (node (node (lf 3288473609) (lf 7527136358968959959068) (lf 3288473609) (lf 3288473609)) (node (lf 35738356162593) (lf 1053952271081750600) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 5903651732698609958920) (lf 7181475939) (lf 7181475939)) (lf 3473723)) (node (node (lf 85837127663781805736280084) (lf 94564442914860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1026938369496318038) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234498218) (lf 6494019602851450667020) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457387)) (node (node (lf 10847144912192639614982) (lf 100061598400566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906480325) (lf 747674512212148236) (lf 15906480325) (lf 15906480325)) (node (lf 2023651) (lf 972878685319921696) (lf 2023651) (lf 2023651)) (lf 819740897712504856))) (node (node (node (lf 13221601413) (lf 126450683084824) (lf 13221601413) (lf 13221601413)) (node (lf 1507506) (lf 7822338327135587500096) (lf 1507506) (lf 1507506)) (node (lf 103971162662587912732344344) (lf 138001058709546) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293455)) (node (node (lf 10182981044251920580612) (lf 7822338307344378200092) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 891813890416492552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211591)) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 16643981402) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726117) (lf 101165136265236) (lf 15906726117) (lf 15906726117)) (lf 3408249)) (node (node (lf 10994736873683535806474) (lf 8486457137089800208438) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1966280) (lf 137999446966292) (lf 1966280) (lf 1966280)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647)) (lf 864785690750451736))) (node (node (node (lf 13422895236) (lf 7084324429206577840156) (lf 13422895236) (lf 13422895236)) (node (lf 101717107859607) (lf 963875879816708160) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1130534360165761072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375389)) (node (node (lf 48929945346069) (lf 1053928081825939484) (lf 48929945346069) (lf 48929945346069)) (node (lf 42336097181763) (lf 126457528238156) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040911015) (lf 738667307118788620) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 87046200935750735069642768) (lf 112161729380396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564270277) (lf 136354743648356) (lf 14564270277) (lf 14564270277)) (node (lf 1648378493627318350) (lf 972874282441244692) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 85763786211335)) (node (node (lf 90673421238059478307651596) (lf 128655075131446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400518164) (lf 1130507970141470742) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018041) (lf 7969786166841337839658) (lf 17249018041) (lf 17249018041)) (lf 6442926104))) (node (node (node (lf 94568470126724) (lf 8486322014807327686684) (lf 94568470126724) (lf 94568470126724)) (node (lf 94905178115550791936065562) (lf 9150666030031676768320) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 630578715964833800) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 85232590831888008332066826) (lf 819749694074175532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1117009263874277460) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081609) (lf 6125012663782550487052) (lf 16712081609) (lf 16712081609)) (lf 3408225)) (node (node (lf 12013887651) (lf 1116987273641721900) (lf 12013887651) (lf 12013887651)) (node (lf 13691871426) (lf 1130494775062216712) (lf 13691871426) (lf 13691871426)) (node (lf 16175177905) (lf 7305631313796454940698) (lf 16175177905) (lf 16175177905)) (lf 13422362635)) (node (node (lf 1564849) (lf 954875276826345530) (lf 1564849) (lf 1564849)) (node (lf 119311441748119) (lf 1130493677161185312) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056429) (lf 1071961177267748926) (lf 2056429) (lf 2056429)) (lf 963880277192015896)))) (node (node (node (node (lf 1597603) (lf 1117009263874179096) (lf 1597603) (lf 1597603)) (node (lf 16174817457) (lf 1053968763756265530) (lf 16174817457) (lf 16174817457)) (node (lf 48934106505241) (lf 1130500274633703462) (lf 48934106505241) (lf 48934106505241)) (lf 3178761)) (node (node (lf 1812111379) (lf 864776896805077020) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 13422559304) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 828752500516749320) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 121506840682651) (lf 1080958476085575724) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217785703672605851654) (lf 9150611998930776129622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 7453250294686092181516) (lf 1941613) (lf 1941613)) (lf 3309935)) (node (node (lf 3288653861) (lf 7379562420672666271798) (lf 3288653861) (lf 3288653861)) (node (lf 8707854107422429315212) (lf 792710508485935116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 7969885240535582031904) (lf 2056403) (lf 2056403)) (lf 918820090991050776))) (node (node (node (lf 188423) (lf 786456) (lf 188423) (lf 188423)) (node (lf 34638307680295) (lf 8486421113790339317824) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043081) (lf 1130514568553513002) (lf 136903762043081) (lf 136903762043081)) (lf 3227925)) (node (node (lf 30238650343447) (lf 8633995046589074866204) (lf 30238650343447) (lf 30238650343447)) (node (lf 6644359235) (lf 112156629221452) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 1071957875511640072) (lf 125909316706469) (lf 125909316706469)) (lf 3457353)) (node (node (lf 6375596055) (lf 8412616112101741101100) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665412) (lf 1053968763756265568) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16175177933) (lf 891797393312530452) (lf 16175177933) (lf 16175177933)) (lf 3506553)) (node (node (lf 128654404575394) (lf 963870382258569270) (lf 128654404575394) (lf 128654404575394)) (node (lf 6107619411) (lf 138000520839188) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743)) (lf 963864884028997656))) (node (node (node (lf 614411) (lf 774704903854850076) (lf 614411) (lf 614411)) (node (lf 9076653869361651925142) (lf 12885639232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1130512370872401982) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 18143619751945) (lf 1053928081825988636) (lf 18143619751945) (lf 18143619751945)) (node (lf 42336097181701) (lf 131955086458956) (lf 42336097181701) (lf 42336097181701)) (node (lf 127008828350631) (lf 101164465160204) (lf 127008828350631) (lf 127008828350631)) (lf 3359063)) (node (node (lf 1319068) (lf 8855392013067104190508) (lf 1319068) (lf 1319068)) (node (lf 14564270217) (lf 136354877866086) (lf 14564270217) (lf 14564270217)) (node (lf 16040943847) (lf 104459913379860) (lf 16040943847) (lf 16040943847)) (lf 819749693805658123)) (node (node (lf 97318390292621) (lf 918839882200645690) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960776315090) (lf 1130491477735243802) (lf 120960776315090) (lf 120960776315090)) (node (lf 1007723) (lf 882806693846089776) (lf 1007723) (lf 1007723)) (lf 475160))) (node (node (node (lf 918828892453707908) (lf 900805692213379100) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362575917) (lf 918844281589432392) (lf 4362575917) (lf 4362575917)) (node (lf 53332690001951) (lf 675614712372822024) (lf 53332690001951) (lf 53332690001951)) (lf 3440941)) (node (node (lf 10470252690) (lf 7822239236948668891180) (lf 10470252690) (lf 10470252690)) (node (lf 117111478853765) (lf 9150611997831264501844) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355549855944) (lf 7231817308207136849932) (lf 136355549855944) (lf 136355549855944)) (lf 3514795)) (node (node (lf 6778298403) (lf 9150611975841031946284) (lf 6778298403) (lf 6778298403)) (node (lf 15705137346) (lf 1130507969201946632) (lf 15705137346) (lf 15705137346)) (node (lf 958563) (lf 855768597904474138) (lf 958563) (lf 958563)) (lf 14362001419)) (node (node (lf 1958059) (lf 116554273030202) (lf 1958059) (lf 1958059)) (node (lf 118211661586583) (lf 792721503602212896) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754267504860) (lf 7969876249829001691198) (lf 140754267504860) (lf 140754267504860)) (lf 1053952271081603096))))) (node (node (node (node (node (lf 548869) (lf 112156629106712) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 14227767354) (lf 1450033) (lf 1450033)) (node (lf 1108004270018969750) (lf 1130522264463933472) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3187075)) (node (node (lf 647179) (lf 1026906483658801180) (lf 647179) (lf 647179)) (node (lf 35738356244511) (lf 8634031099575349706824) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 855758700151996424) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031)) (node (node (lf 33537319477275) (lf 8633895976193365557292) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182341) (lf 8855491114249139077204) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 8781343810401557757964) (lf 61030076604459) (lf 61030076604459)) (lf 3506533)) (node (node (lf 11611185285) (lf 8855491092258906521644) (lf 11611185285) (lf 11611185285)) (node (lf 12249124504285601153036) (lf 1130522262853320712) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007715) (lf 7969759139746015428640) (lf 1007715) (lf 1007715)) (lf 15301640203))) (node (node (node (lf 1409392645) (lf 1080981565829988376) (lf 1409392645) (lf 1409392645)) (node (lf 1499315) (lf 7822320312737077985344) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 1130511269750145062) (lf 66526426865737) (lf 66526426865737)) (lf 3195149)) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 141300197695649) (lf 128656283091016) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442819) (lf 828755799051681800) (lf 15772442819) (lf 15772442819)) (lf 3506497)) (node (node (lf 990879889489084556) (lf 7822284272944942678060) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023044291) (lf 136353804124246) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 891789698342109196) (lf 7584194661) (lf 7584194661)) (lf 3457393)) (node (node (lf 162730271342600) (lf 109963377180726) (lf 162730271342600) (lf 162730271342600)) (node (lf 7449731143) (lf 909804098797781004) (lf 7449731143) (lf 7449731143)) (node (lf 1126035161941164210) (lf 828759099465662500) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1026906483658555416))) (node (node (node (lf 4899151881) (lf 1080992560946429976) (lf 4899151881) (lf 4899151881)) (node (lf 11437512780695877238806) (lf 7896161332227578953792) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117012018962530504) (lf 101166881923120) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293463)) (node (node (lf 118209782145171) (lf 954848889352650780) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 1117004865827766348) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7969876220142187741192) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 35736342732825) (lf 918828888023990316) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646791) (lf 16107044960) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 891800691847462932) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 33538124898317) (lf 1026920777310273590) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134419) (lf 1130488178931875862) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7231979452087373643814) (lf 2039929) (lf 2039929)) (lf 1116987273641295896))) (node (node (node (lf 81000834017446539126980612) (lf 8855211860285916020764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 12885688384) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1130514570432561222) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 10330573015638421454856) (lf 125354795368476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 97926090784102505085681668) (lf 9150548947436481200212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023753) (lf 972854491231715340) (lf 15504023753) (lf 15504023753)) (lf 3391835)) (node (node (lf 6644097059) (lf 1035922479141044268) (lf 6644097059) (lf 6644097059)) (node (lf 58829174300739) (lf 138002266234954) (lf 58829174300739) (lf 58829174300739)) (node (lf 202317723697200) (lf 7969741119849947774998) (lf 202317723697200) (lf 202317723697200)) (lf 918834384642424843)) (node (node (lf 130303739076749) (lf 1035933474257109050) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 138001058578458) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007709) (lf 7231979457584931782704) (lf 1007709) (lf 1007709)) (lf 105559559241752)))) (node (node (node (node (lf 548899) (lf 13690830872) (lf 548899) (lf 548899)) (node (lf 62126769446957) (lf 128649974726714) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 1130496975964553252) (lf 48934106603593) (lf 48934106603593)) (lf 3252619)) (node (node (lf 2214731789) (lf 1116978477548388380) (lf 2214731789) (lf 2214731789)) (node (lf 12953575607) (lf 963880277863219272) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098144) (lf 828744803935240200) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522871)) (node (node (lf 51129505521685) (lf 918828887084318764) (lf 51129505521685) (lf 51129505521685)) (node (lf 8412670170696942895236) (lf 136353669906516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307900137643) (lf 7969732107153134878732) (lf 130307900137643) (lf 130307900137643)) (lf 3457383)) (node (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980237) (lf 1130488178260787212) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 855785095008075808) (lf 679987) (lf 679987)) (lf 16643981319))) (node (node (node (lf 11074084997) (lf 128649974726680) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 8633977051981774651456) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 137999850127398) (lf 53332287234073) (lf 53332287234073)) (lf 3211535)) (node (node (lf 46731190542357) (lf 900805693824106524) (lf 46731190542357) (lf 46731190542357)) (node (lf 1153027620231119008) (lf 954875277229064268) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930162520133) (lf 7969786148149640167432) (lf 59930162520133) (lf 59930162520133)) (lf 3195205)) (node (node (lf 2214846487) (lf 8486367059599694495788) (lf 2214846487) (lf 2214846487)) (node (lf 126458200129735) (lf 15435874394) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315693613) (lf 720658405899026452) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 58826892337187) (lf 112162400469046) (lf 58826892337187) (lf 58826892337187)) (node (lf 1671368) (lf 137998775795732) (lf 1671368) (lf 1671368)) (node (lf 8121147495) (lf 855774095462613028) (lf 8121147495) (lf 8121147495)) (lf 1116978477548142616))) (node (node (node (lf 13422895236) (lf 16643981336) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 8855392024062220468288) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 1130514568956166192) (lf 52232909905947) (lf 52232909905947)) (lf 3195163)) (node (node (lf 14362787991) (lf 116558702215196) (lf 14362787991) (lf 14362787991)) (node (lf 15235375299) (lf 8855464088253328293964) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 675616911396077580) (lf 15504007367) (lf 15504007367)) (lf 3490125)) (node (node (lf 53328528744465) (lf 8633995055385167888428) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564270277) (lf 128658162139236) (lf 14564270277) (lf 14564270277)) (node (lf 13503521126143666995278) (lf 972868784883023892) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3506557)) (node (node (lf 90671650296583557193433100) (lf 8634103147273783115830) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972254741) (lf 1130496975025029142) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307144792) (lf 7969885243834116915238) (lf 206716307144792) (lf 206716307144792)) (lf 12214255640))) (node (node (node (lf 112710479093893) (lf 7527091322972686172188) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550665770) (lf 8855473088855513284672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 138002266046538) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 32437539397651) (lf 128653330300956) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907571876035) (lf 1035944469373648980) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712081637) (lf 6272568601973985820684) (lf 16712081637) (lf 16712081637)) (lf 3318163)) (node (node (lf 15235063971) (lf 1035922479141093420) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1130488177992351752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248952559) (lf 855785094336987158) (lf 17248952559) (lf 17248952559)) (lf 475147)) (node (node (lf 1062946280693858444) (lf 12885426234) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 1130514567479771162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 761917) (lf 7969885249331675054128) (lf 761917) (lf 761917)) (lf 12885426200)))) (node (node (node (node (lf 1597573) (lf 1035944469373550616) (lf 1597573) (lf 1597573)) (node (lf 62126769446929) (lf 131948912312378) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 1130514568150859812) (lf 66526963769431) (lf 66526963769431)) (lf 3482023)) (node (node (lf 3288604689) (lf 7822284264148849655836) (lf 3288604689) (lf 3288604689)) (node (lf 1441187619047702576) (lf 1117002666804461640) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181492323) (lf 828750301493461000) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 1026915279751823404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 1080981565830070358) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234301610) (lf 828755799320117260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506539)) (node (node (lf 15503515811) (lf 1035927976698921014) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 1130494775330652172) (lf 13758931085) (lf 13758931085)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635)) (lf 85765799510040))) (node (node (node (lf 13221798021) (lf 128649974775832) (lf 13221798021) (lf 13221798021)) (node (lf 1458340) (lf 7896125303430559924288) (lf 1458340) (lf 1458340)) (node (lf 103972048106303450790821912) (lf 1130507971483648042) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326223)) (node (node (lf 10182981046451145187332) (lf 918820092333621276) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4765294659) (lf 116561923440716) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 909828288926007304) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 4228112411) (lf 105564659515436) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1053967664244621408) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 855766396733407252) (lf 15906726093) (lf 15906726093)) (lf 3424633)) (node (node (lf 10994736881380117200906) (lf 8855392018564662329398) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 137999715434516) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7969786164642314584102) (lf 7986667575) (lf 7986667575)) (lf 900814488306286616))) (node (node (node (lf 106507) (lf 7527046286976412385308) (lf 106507) (lf 106507)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 104465953628222) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391773)) (node (node (lf 18143619768329) (lf 10469720092) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505150531) (lf 8855491109851092566092) (lf 55530505150531) (lf 55530505150531)) (node (lf 16577781959) (lf 747674506507747340) (lf 16577781959) (lf 16577781959)) (lf 3473749)) (node (node (lf 87046201075363972919820304) (lf 954857685445673004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502109321) (lf 8855491124144743727206) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 104465953177620) (lf 132507192090855) (lf 132507192090855)) (lf 196619)) (node (node (lf 90673421238057828838834188) (lf 131953610063926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307530437) (lf 1130514567211335702) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711884985) (lf 7453340383171314171946) (lf 16711884985) (lf 16711884985)) (lf 125351036928024))) (node (node (node (lf 112160656171140) (lf 8855256896282189807644) (lf 112160656171140) (lf 112160656171140)) (node (lf 4362575931) (lf 131954281152576) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034767) (lf 5682227753418909384712) (lf 53332690034767) (lf 53332690034767)) (lf 3309867)) (node (node (lf 10470252690) (lf 7084369473998944649260) (lf 10470252690) (lf 10470252690)) (node (lf 117111747322053) (lf 14227865684) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549855972) (lf 6272586616372495335436) (lf 136355549855972) (lf 136355549855972)) (lf 3440993)) (node (node (lf 15235113123) (lf 11543511084) (lf 15235113123) (lf 15235113123)) (node (lf 128656552321218) (lf 1130496974085505032) (lf 128656552321218) (lf 128656552321218)) (node (lf 2105585) (lf 7969714100451206758426) (lf 2105585) (lf 2105585)) (lf 13690830859)) (node (node (lf 1958065) (lf 1026932871938015290) (lf 1958065) (lf 1958065)) (node (lf 135804250415303) (lf 1130494776672829472) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056413) (lf 972886383511928902) (lf 2056413) (lf 2056413)) (lf 109957203165208)))) (node (node (node (node (lf 106663500726404) (lf 14227767320) (lf 106663500726404) (lf 106663500726404)) (node (lf 132504104607917) (lf 15435874362) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 101166210785318) (lf 66526426882073) (lf 66526426882073)) (lf 3211529)) (node (node (lf 5570207763) (lf 8412580074508629049372) (lf 5570207763) (lf 5570207763)) (node (lf 106115691389089) (lf 8634103157169387765832) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 7969732104954111623176) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 121506572230797) (lf 1116987273641410604) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848774) (lf 125358687682646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194667) (lf 7969759128750899150860) (lf 7584194667) (lf 7584194667)) (lf 3342703)) (node (node (lf 2617548809) (lf 7822284278442500816950) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 1130500272888872972) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 972865486751203360) (lf 2056371) (lf 2056371)) (lf 954848888546885656))) (node (node (node (lf 319495) (lf 1035953265466703896) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 8633995066380284166208) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 1130522265135022122) (lf 136903762026697) (lf 136903762026697)) (lf 3162391)) (node (node (lf 47832447000599) (lf 8855355975473992138780) (lf 47832447000599) (lf 47832447000599)) (node (lf 13356277955) (lf 13690945612) (lf 13356277955) (lf 13356277955)) (node (lf 15906676901) (lf 7231979435594699227144) (lf 15906676901) (lf 15906676901)) (lf 3162443)) (node (node (lf 6375858207) (lf 8633977040986658373676) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188665352) (lf 15435874400) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175177901) (lf 972862187813158932) (lf 16175177901) (lf 16175177901)) (lf 3539321)) (node (node (lf 1417261) (lf 8412679167994082541622) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 16845832212) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 909828290939273254) (lf 16577781975) (lf 16577781975)) (lf 94564040146968))) (node (node (node (lf 1155085) (lf 774704904257503260) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 1026926274868412480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 1130514569895690302) (lf 6241869901) (lf 6241869901)) (lf 3178785)) (node (node (lf 48930482233365) (lf 1080949679992864796) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042054213) (lf 136353133035596) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 855760899175251980) (lf 135805189808295) (lf 135805189808295)) (lf 3424599)) (node (node (lf 1573025) (lf 9150539918246993887276) (lf 1573025) (lf 1573025)) (node (lf 1646729) (lf 131957099724906) (lf 1646729) (lf 1646729)) (node (lf 131957436268774) (lf 972886377069330452) (lf 131957436268774) (lf 131957436268774)) (lf 94561892663303)) (node (node (lf 95119232770189) (lf 954868679756480570) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708356) (lf 1130493676758532122) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007707) (lf 891813893100847152) (lf 1007707) (lf 1007707)) (lf 900825483422728216))) (node (node (node (lf 139275) (lf 918820090991296540) (lf 139275) (lf 139275)) (node (lf 4362575901) (lf 8486421118188385828936) (lf 4362575901) (lf 4362575901)) (node (lf 12913153249393756454942) (lf 693629111150739464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325)) (node (node (lf 1269906) (lf 7896026213243641315372) (lf 1269906) (lf 1269906)) (node (lf 125907571875973) (lf 125358553464916) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355549839560) (lf 7305604284502109274124) (lf 136355549839560) (lf 136355549839560)) (lf 3375461)) (node (node (lf 6778363941) (lf 125355869110316) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 828753601639006240) (lf 1007735) (lf 1007735)) (lf 737287)) (node (node (lf 1564839) (lf 116554675683386) (lf 1564839) (lf 1564839)) (node (lf 1108004270019068102) (lf 1130500274231050272) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249018097) (lf 7969885257028256448574) (lf 17249018097) (lf 17249018097)) (lf 1117002666804314136))))) (node (node (node (node (node (lf 548871) (lf 1026932871938015256) (lf 548871) (lf 548871)) (node (lf 4362477613) (lf 117654187327546) (lf 4362477613) (lf 4362477613)) (node (lf 1108003719927611542) (lf 137999447474208) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195139)) (node (node (lf 647199) (lf 1035913683047759900) (lf 647199) (lf 647199)) (node (lf 1432179870104240158) (lf 9150539933640156676168) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 12986944728738600517664) (lf 972852292208459784) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408183)) (node (node (lf 15944730714125) (lf 8855256905078282829868) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 128657088397396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176133265261609034) (lf 7231844329804901122060) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539301)) (node (node (lf 15369347237) (lf 128654404042796) (lf 15369347237) (lf 15369347237)) (node (lf 12249124504285601103884) (lf 137997836861448) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007699) (lf 765699903891783712) (lf 1007699) (lf 1007699)) (lf 15435874315))) (node (node (node (lf 4630618117) (lf 1117010363385823256) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 7896107289032050409536) (lf 1466531) (lf 1466531)) (node (lf 48933972287513) (lf 1130512369261789222) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 141300197630113) (lf 131954818023496) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442787) (lf 7453250292487068925960) (lf 15772442787) (lf 15772442787)) (lf 3522881)) (node (node (lf 120956816408716) (lf 7896071249239915102252) (lf 120956816408716) (lf 120956816408716)) (node (lf 117661167575234) (lf 786522) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584194637) (lf 909804096851623948) (lf 7584194637) (lf 7584194637)) (lf 3482023)) (node (node (lf 162730942447624) (lf 7822338321638029361206) (lf 162730942447624) (lf 162730942447624)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 7969786163542802956324) (lf 991349) (lf 991349)) (lf 1035913683047514136))) (node (node (node (lf 79791760533807327459983364) (lf 15704342552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091763) (lf 954868680561950784) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354006221000) (lf 1130507971886301232) (lf 136354006221000) (lf 136354006221000)) (lf 3326231)) (node (node (lf 12215050386) (lf 8486457122796149047324) (lf 12215050386) (lf 12215050386)) (node (lf 14161600707) (lf 13690994764) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 7969885227341442498568) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391821)) (node (node (lf 53328528777241) (lf 918828888426643500) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512009) (lf 16643981408) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 972865486348091412) (lf 62129856929895) (lf 62129856929895)) (lf 3416479)) (node (node (lf 33538393350181) (lf 1035927976699232310) (lf 33538393350181) (lf 33538393350181)) (node (lf 963886882651390098) (lf 1130491477466808342) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693419988264583256) (lf 7969849215037097885734) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 11543085080))) (node (node (node (lf 81000834017453136398098442) (lf 9150359765465805717532) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 136352328261814) (lf 8486529200181396406336) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820749) (lf 138001997611078) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 10330573015638421438472) (lf 8634112140179386712092) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 97926681079912863791333380) (lf 117661971955796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 76972122341388) (lf 16712081639) (lf 16712081639)) (lf 3440987)) (node (node (lf 11208532131) (lf 1053936877918961708) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1130480481410842632) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952559) (lf 7453250300183650320406) (lf 17248952559) (lf 17248952559)) (lf 1080963973643681803)) (node (node (lf 1062946280693907620) (lf 1053947873035026490) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 1130507970409906202) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007677) (lf 855780692532379696) (lf 1007677) (lf 1007677)) (lf 1026926274868150296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963886874261880856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362477585) (lf 737338) (lf 4362477585) (lf 4362477585)) (node (lf 66526426882133) (lf 1130500274499485732) (lf 66526426882133) (lf 66526426882133)) (lf 3285391)) (node (node (lf 3288473613) (lf 10469457948) (lf 3288473613) (lf 3288473613)) (node (lf 12886466742) (lf 9150548940839411433544) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 7010438362724686807048) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 33537319477261) (lf 954857684640153644) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412670172895966150788) (lf 117654187360342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207851638955) (lf 828753600296828940) (lf 129207851638955) (lf 129207851638955)) (lf 3391851)) (node (node (lf 1368103) (lf 864791188308705334) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1130491476795719692) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 882806692772347936) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 16643981323))) (node (node (node (lf 13221568645) (lf 737304) (lf 13221568645) (lf 13221568645)) (node (lf 12416606373) (lf 9150485886046581620800) (lf 12416606373) (lf 12416606373)) (node (lf 66526963769369) (lf 1130534359494672422) (lf 66526963769369) (lf 66526963769369)) (lf 3244303)) (node (node (lf 10182728842672787832836) (lf 9150485866255372320796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231053472) (lf 954875277631717452) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13134604257418382426180) (lf 855785093397463048) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973)) (node (node (lf 4228128799) (lf 8633941012189639344172) (lf 4228128799) (lf 4228128799)) (node (lf 126458200121538) (lf 15704342618) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315497005) (lf 747680004065902612) (lf 7315497005) (lf 7315497005)) (lf 3252619)) (node (node (lf 58827831877675) (lf 954863183003811894) (lf 58827831877675) (lf 58827831877675)) (node (lf 16107798728) (lf 137999044263956) (lf 16107798728) (lf 16107798728)) (node (lf 8121147479) (lf 828755801064947750) (lf 8121147479) (lf 8121147479)) (lf 10469212184))) (node (node (node (lf 13422895236) (lf 6715389547731715719196) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091735) (lf 9150539929242110165056) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1130522265537675312) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 18143619768341) (lf 963856088607408156) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 9150611993433217990732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 693631310173995020) (lf 15504007335) (lf 15504007335)) (lf 3375445)) (node (node (lf 53330676293657) (lf 8855355984270085161004) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646789) (lf 9150666049822886068324) (lf 1646789) (lf 1646789)) (node (lf 1648379043718709326) (lf 909820588183601172) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 3539325)) (node (node (lf 90673421238059478307651620) (lf 125356540198966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 1130500273559961622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130745) (lf 828759099868315690) (lf 16712130745) (lf 16712130745)) (lf 109955995090968))) (node (node (node (lf 112711552835717) (lf 7896026204447548293148) (lf 112711552835717) (lf 112711552835717)) (node (lf 94905178124558541550665754) (lf 126456722931776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 1130534361910591562) (lf 14832803997) (lf 14832803997)) (lf 3522857)) (node (node (lf 50031738724379) (lf 131951865233436) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 1053958868151566420) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175112393) (lf 7453160222693544607756) (lf 16175112393) (lf 16175112393)) (lf 3342687)) (node (node (lf 12013854883) (lf 1053936877919010860) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130491476527284232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 972878684648833046) (lf 1974509) (lf 1974509)) (lf 12885426183)) (node (node (lf 1450155) (lf 109957605818426) (lf 1450155) (lf 1450155)) (node (lf 103367511405016791359471638) (lf 137999044821018) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020074998952721350716) (lf 891817192172601406) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 918844280247222296)))) (node (node (node (node (lf 1335443) (lf 1053958868151468056) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333661712) (lf 786490) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348761) (lf 1130534359360454692) (lf 53332287348761) (lf 53332287348761)) (lf 3514795)) (node (node (lf 1204243) (lf 7896071240443822080028) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702560) (lf 13422510152) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504023779) (lf 7010483398720960593928) (lf 15504023779) (lf 15504023779)) (lf 3162431)) (node (node (lf 85837127663780156267462668) (lf 1035922479140782124) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687899719) (lf 1117010363385905238) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224435015574619766954) (lf 7010528436916257636364) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3162479)) (node (node (lf 127005875298467) (lf 1053942375476838454) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738445) (lf 765688910721662988) (lf 14832738445) (lf 14832738445)) (node (lf 2023603) (lf 855771896439357472) (lf 2023603) (lf 2023603)) (lf 864776894657298456))) (node (node (node (lf 882795696314450053) (lf 131948912312344) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1507492) (lf 918839883542921280) (lf 1507492) (lf 1507492)) (node (lf 119311441764553) (lf 1130511270018580522) (lf 119311441764553) (lf 119311441764553)) (lf 3178773)) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 963882476886474828) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382180388) (lf 972878683709308936) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3260743)) (node (node (lf 6375596059) (lf 7822320301741961707564) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1117018059967332448) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 972859988789870612) (lf 15906726061) (lf 15906726061)) (lf 3449251)) (node (node (lf 15772000427) (lf 116560447045686) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 137999849668628) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 855785095410728998) (lf 16712130791) (lf 16712130791)) (lf 918828887084204056))) (node (node (node (lf 221195) (lf 7822194192156302082076) (lf 221195) (lf 221195)) (node (lf 135802102669463) (lf 105559559454784) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 138001461477438) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 48930482233367) (lf 1026906483659112476) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734412161093) (lf 128656551526476) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 765688905285664780) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 87046201075363972919787536) (lf 8412670155297269645356) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495625) (lf 128658296356966) (lf 13490495625) (lf 13490495625)) (node (lf 16175194347) (lf 118759604551700) (lf 16175194347) (lf 16175194347)) (lf 10469212167)) (node (node (lf 90673421238059478307602444) (lf 136351656640566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510599237829) (lf 137998776385558) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315055288) (lf 7969903260431649685546) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 126450682773528))) (node (node (node (lf 112161729912964) (lf 100066027552796) (lf 112161729912964) (lf 112161729912964)) (node (lf 4094124077) (lf 136352327729216) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034719) (lf 5903588682303826657288) (lf 53332690034719) (lf 53332690034719)) (lf 3326251)) (node (node (lf 10470252690) (lf 7379517379178834346028) (lf 10470252690) (lf 10470252690)) (node (lf 125907840344261) (lf 8486529211176512684116) (lf 125907840344261) (lf 125907840344261)) (node (lf 131956832239816) (lf 828747003226963980) (lf 131956832239816) (lf 131956832239816)) (lf 3473761)) (node (node (lf 8338730055520019054755) (lf 8634103141776224976940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15705145547) (lf 1130500272620437512) (lf 15705145547) (lf 15705145547)) (node (lf 1974449) (lf 828753601236353050) (lf 1974449) (lf 1974449)) (lf 14227767307)) (node (node (lf 1400999) (lf 1053954470104891450) (lf 1400999) (lf 1400999)) (node (lf 119311441649815) (lf 1130496975696117792) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105565) (lf 1071975470918910040) (lf 2105565) (lf 2105565)) (lf 109957605818392)))) (node (node (node (node (lf 872488965) (lf 117653784674328) (lf 872488965) (lf 872488965)) (node (lf 131954281685164) (lf 15704342586) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287332425) (lf 101166210834470) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 1812127763) (lf 8486367050803601473564) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744801) (lf 125357748158536) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772475619) (lf 828753600028393480) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 121506840682637) (lf 11543199788) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 126458199326806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 765688908775505932) (lf 7315742821) (lf 7315742821)) (lf 3375473)) (node (node (lf 3288653833) (lf 8855301946572114755638) (lf 3288653833) (lf 3288653833)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795)) (lf 963856087935844376))) (node (node (node (lf 581639) (lf 15301640216) (lf 581639) (lf 581639)) (node (lf 65425170161703) (lf 8855355995265201438784) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117012018962530504) (lf 138000118562858) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 9150503880653881835548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 1026932871938179148) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 7305766411889671651336) (lf 15369543845) (lf 15369543845)) (lf 3195211)) (node (node (lf 1318945) (lf 8855337969871575646252) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1080992560946430048) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 101165807435796) (lf 15906676941) (lf 15906676941)) (lf 3187075)) (node (node (lf 26941055131685) (lf 8486466144289054965814) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 138001460477972) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943)) (lf 94564442800152))) (node (node (node (lf 42334217805837) (lf 8412490002516081475612) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 1035933474257371200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 138001460740158) (lf 6241869853) (lf 6241869853)) (lf 3211553)) (node (node (lf 48929945329673) (lf 10469769244) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 963886874932985940) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 882782497342128140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178841)) (node (node (lf 12886220956) (lf 116559775957036) (lf 12886220956) (lf 12886220956)) (node (lf 14564270217) (lf 136355146301546) (lf 14564270217) (lf 14564270217)) (node (lf 1974385) (lf 828750302432985110) (lf 1974385) (lf 1974385)) (lf 94561892663307)) (node (node (lf 130303739125901) (lf 105559156588602) (lf 130303739125901) (lf 130303739125901)) (node (lf 120960574963908) (lf 1130494776270176282) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007675) (lf 909828291610361904) (lf 1007675) (lf 1007675)) (lf 954868679756480536))) (node (node (node (lf 253969) (lf 954848888547131420) (lf 253969) (lf 253969)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 12913148743045081579550) (lf 720650709317615624) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522861)) (node (node (lf 1286173) (lf 819749696624312364) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 8634112170965712289876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 7453178237092054122508) (lf 1925227) (lf 1925227)) (lf 3391845)) (node (node (lf 11611185315) (lf 8634112148975479734316) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 7969741125347505913888) (lf 974947) (lf 974947)) (lf 737291)) (node (node (lf 1958055) (lf 1035944469373550650) (lf 1958055) (lf 1958055)) (node (lf 972895731106496662) (lf 1130507970812559392) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249018049) (lf 972881979425620030) (lf 17249018049) (lf 17249018049)) (lf 13422362648))))) (node (node (node (node (node (lf 155659) (lf 1080976068271767576) (lf 155659) (lf 155659)) (node (lf 3288702993) (lf 14362001466) (lf 3288702993) (lf 3288702993)) (node (lf 1777753) (lf 1130534359092019232) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 9961593097067841011718) (lf 1053928081825677340) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1432179870104207390) (lf 116561655005256) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1585320401457348640) (lf 5903633718300100444168) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424567)) (node (node (lf 33537051025421) (lf 100067101294636) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 9150666041026793046100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261609002) (lf 7305631306099873546252) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359079)) (node (node (lf 125905692565637) (lf 9150666019036560490540) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 1130534357481406472) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 828759099197227040) (lf 811091) (lf 811091)) (lf 15704342539))) (node (node (node (lf 4630683653) (lf 14362001432) (lf 4630683653) (lf 4630683653)) (node (lf 1466515) (lf 900825485033406528) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 1130514568285077542) (lf 66526426865689) (lf 66526426865689)) (lf 3293453)) (node (node (lf 14161240211) (lf 7822320292945868685340) (lf 14161240211) (lf 14161240211)) (node (lf 869299194036617376) (lf 136352864600136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8634112179769926238370) (lf 7969759126551875895304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 120957017759884) (lf 864785692898099244) (lf 120957017759884) (lf 120957017759884)) (node (lf 126457260597442) (lf 15301640282) (lf 126457260597442) (lf 126457260597442)) (node (lf 7584194605) (lf 8781559983183671934988) (lf 7584194605) (lf 7584194605)) (lf 3539313)) (node (node (lf 162730942431240) (lf 918834385582129206) (lf 162730942431240) (lf 162730942431240)) (node (lf 16174915785) (lf 137998105296908) (lf 16174915785) (lf 16174915785)) (node (lf 958565) (lf 855785095276511268) (lf 958565) (lf 958565)) (lf 1053928081825431576))) (node (node (node (lf 1122436) (lf 1117024657037197336) (lf 1122436) (lf 1122436)) (node (lf 101717107957927) (lf 8486457142587358347328) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 1130511270421233712) (lf 136354006204616) (lf 136354006204616)) (lf 3490073)) (node (node (lf 14362534034) (lf 8855392004271011168284) (lf 14362534034) (lf 14362534034)) (node (lf 15235342531) (lf 8486529206778466173004) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 7969903241739952013320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440973)) (node (node (lf 53330676293661) (lf 8412634126500250615852) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270279) (lf 126459138850916) (lf 14564270279) (lf 14564270279)) (node (lf 62129856929871) (lf 101166210138132) (lf 62129856929871) (lf 62129856929871)) (lf 3441021)) (node (node (lf 26941055082509) (lf 1080963973644025910) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 855775194974240806) (lf 206716307161204) (lf 206716307161204)) (lf 900819985864507416))) (node (node (node (lf 81000834017453136196747268) (lf 94568469331996) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638710399003) (lf 9150611986836148224064) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (lf 3408169)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 14227816532) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175128777) (lf 1071933684510261260) (lf 16175128777) (lf 16175128777)) (lf 3473755)) (node (node (lf 11476967587) (lf 11543461932) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 137997836255240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 828759098526138390) (lf 1974511) (lf 1974511)) (lf 12214255623)) (node (node (lf 1062946280693907596) (lf 1080969471201902650) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 1130511268944838682) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 7305793455477668479024) (lf 893021) (lf 893021)) (lf 1035933474257109016)))) (node (node (node (node (lf 1204357) (lf 116554675683352) (lf 1204357) (lf 1204357)) (node (lf 7583834161) (lf 125351037239354) (lf 7583834161) (lf 7583834161)) (node (lf 48934106603545) (lf 138001058660388) (lf 48934106603545) (lf 48934106603545)) (lf 3318163)) (node (node (lf 2214731785) (lf 7379562406379015110684) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7969669054559328321544) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 33537050976269) (lf 94564040261676) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167501956) (lf 14362034262) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023324234498250) (lf 747674510265991180) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003)) (node (node (lf 6912663591) (lf 954863182198292534) (lf 6912663591) (lf 6912663591)) (node (lf 14832738501) (lf 1130493675819008012) (lf 14832738501) (lf 14832738501)) (node (lf 2056439) (lf 891813892027105312) (lf 2056439) (lf 2056439)) (lf 774704900767711256))) (node (node (node (lf 11074117765) (lf 125351037239320) (lf 11074117765) (lf 11074117765)) (node (lf 12349489316) (lf 109964048269376) (lf 12349489316) (lf 12349489316)) (node (lf 66526426767385) (lf 1130500274902138922) (lf 66526426767385) (lf 66526426767385)) (lf 3260687)) (node (node (lf 83418980732527781374738436) (lf 109961632350236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1153027619828400288) (lf 8486457149184428113996) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13134604257418382426148) (lf 882806691161735176) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162439)) (node (node (lf 6375612447) (lf 8855301941074556616748) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 16107044954) (lf 1646665) (lf 1646665)) (node (lf 16175177963) (lf 792716001010696212) (lf 16175177963) (lf 16175177963)) (lf 3375481)) (node (node (lf 10994520700901422022666) (lf 8412670160794827784246) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1966284) (lf 87969184874516) (lf 1966284) (lf 1966284)) (node (lf 8121147447) (lf 7453250308979743342630) (lf 8121147447) (lf 8121147447)) (lf 819749693805658136))) (node (node (node (lf 1638537) (lf 774704901707366428) (lf 1638537) (lf 1638537)) (node (lf 135802505339063) (lf 116561118134336) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 138000521216048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277083)) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 720652908340871180) (lf 16040911047) (lf 16040911047)) (lf 3391829)) (node (node (lf 87045020344130017658339344) (lf 9150503889449974857772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490495625) (lf 131956697071716) (lf 13490495625) (lf 13490495625)) (node (lf 1648379043718676558) (lf 101166881308692) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 3383707)) (node (node (lf 90673421184014633310388236) (lf 126456051843126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632852) (lf 138001058545686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018073) (lf 7453277332776530870314) (lf 17249018073) (lf 17249018073)) (lf 116553870163992))) (node (node (node (lf 112711552966797) (lf 819740900531290140) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558541550600218) (lf 128655746220096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 138004682096734) (lf 14832738461) (lf 14832738461)) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 136349911810076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 1080980466318442580) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711983305) (lf 5903651734897633214476) (lf 16711983305) (lf 16711983305)) (lf 3375457)) (node (node (lf 15235080355) (lf 1080958476085887020) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1130493675550572552) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177905) (lf 7231844337501482516506) (lf 16175177905) (lf 16175177905)) (lf 12885426187)) (node (node (lf 1450151) (lf 13422362682) (lf 1450151) (lf 1450151)) (node (lf 119311441748167) (lf 1130534358689366042) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105595) (lf 972881985465417790) (lf 2105595) (lf 2105595)) (lf 954873077803057176)))) (node (node (node (node (lf 1597587) (lf 1080980466318344216) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 15301640250) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882121) (lf 1130496976098770982) (lf 66526426882121) (lf 66526426882121)) (lf 3547567)) (node (node (lf 1543675923) (lf 864776896402423836) (lf 1543675923) (lf 1543675923)) (node (lf 1441187618913386528) (lf 1117002666804510792) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15772459235) (lf 7969714090555602108424) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 88521223397517) (lf 1053936877918699564) (lf 88521223397517) (lf 88521223397517)) (node (lf 98530627489893313900199942) (lf 14362083414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444022773874507946) (lf 7305676342096147333132) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3285391)) (node (node (lf 126456052375714) (lf 12214288438) (lf 126456052375714) (lf 126456052375714)) (node (lf 15906480269) (lf 1130496974353940492) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 7969876233336327274528) (lf 2056419) (lf 2056419)) (lf 900805692213133336))) (node (node (node (lf 73735) (lf 136347495694360) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 8412634137495366893632) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 1130512369530224682) (lf 136903762043093) (lf 136903762043093)) (lf 3195157)) (node (node (lf 30238247673875) (lf 8486421093999130017820) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033746499) (lf 117661435084876) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 101164197330952) (lf 15369789605) (lf 15369789605)) (lf 3342663)) (node (node (lf 4228112407) (lf 900814489917128748) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 15301640288) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 882790193923571732) (lf 16175177957) (lf 16175177957)) (lf 3473785)) (node (node (lf 129204227498147) (lf 963870381855916086) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 138000118136852) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 882806693175001126) (lf 16712130775) (lf 16712130775)) (lf 954857684640038936))) (node (node (node (lf 352267) (lf 7895981168451274506268) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 1053947873035239488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1130511271360757822) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 48929945346057) (lf 1035913683048071196) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 9150666036628746534988) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 792710503452540940) (lf 15503777959) (lf 15503777959)) (lf 3539285)) (node (node (lf 12886220956) (lf 8634031084182186917932) (lf 12886220956) (lf 12886220956)) (node (lf 1777865) (lf 131956831289446) (lf 1777865) (lf 1777865)) (node (lf 16175194343) (lf 972881979022753812) (lf 16175194343) (lf 16175194343)) (lf 10469212171)) (node (node (lf 97318390292645) (lf 900825483422728250) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217476) (lf 1130534358420930582) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 855785096081817648) (lf 2056315) (lf 2056315)) (lf 128649974464536))) (node (node (node (lf 112161730035853) (lf 864776894657544220) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124061) (lf 7822338331533634011208) (lf 4094124061) (lf 4094124061)) (node (lf 53332690001999) (lf 7969624018563054534664) (lf 53332690001999) (lf 53332690001999)) (lf 3391789)) (node (node (lf 1278107) (lf 7527091331768779194412) (lf 1278107) (lf 1278107)) (node (lf 125908377215173) (lf 8634103163766457532500) (lf 125908377215173) (lf 125908377215173)) (node (lf 136354878750920) (lf 7010456379322219577356) (lf 136354878750920) (lf 136354878750920)) (lf 3490145)) (node (node (lf 1351717) (lf 8855464070661142249516) (lf 1351717) (lf 1351717)) (node (lf 128656552321218) (lf 138001058430984) (lf 128656552321218) (lf 128656552321218)) (node (lf 17248952497) (lf 7453340374375221149722) (lf 17248952497) (lf 17248952497)) (lf 1035945568885194763)) (node (node (lf 1564843) (lf 13690830906) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 792721503199559712) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 7305793463174249873470) (lf 1941725) (lf 1941725)) (lf 1026930672914726936)))) (node (node (node (node (lf 1409359877) (lf 117654187327512) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 16107044922) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 138001058676774) (lf 66526963769429) (lf 66526963769429)) (lf 3326217)) (node (node (lf 10403111059) (lf 8633941003393546321948) (lf 10403111059) (lf 10403111059)) (node (lf 106115288670369) (lf 126457259802696) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 7010510420318724866056) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 87971467575436) (lf 7379562415175108132908) (lf 87971467575436) (lf 87971467575436)) (node (lf 118210990497987) (lf 128657222615126) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315742797) (lf 7969786150348663422988) (lf 7315742797) (lf 7315742797)) (lf 3408241)) (node (node (lf 3288637449) (lf 105565330604086) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 1130512367516958732) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7969741127546529169444) (lf 1859763) (lf 1859763)) (lf 85767946993688))) (node (node (node (lf 1677795333) (lf 1080990361923141656) (lf 1677795333) (lf 1677795333)) (node (lf 11437512784544503578662) (lf 9150503900445091135552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311374647496) (lf 1130534359763107882) (lf 119311374647496) (lf 119311374647496)) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 112160655638556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161584323) (lf 1053954470105055308) (lf 14161584323) (lf 14161584323)) (node (lf 1062975421309026468) (lf 7969849198544423469064) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244363)) (node (node (lf 35736342749209) (lf 109962706092076) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490512069) (lf 15704342624) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 855771894291628052) (lf 15906676909) (lf 15906676909)) (lf 3219847)) (node (node (lf 26941055131661) (lf 117659958689846) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 138002265882644) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 101166210596902) (lf 16577650871) (lf 16577650871)) (lf 1026915279751708696))) (node (node (node (lf 80999653353768227677749252) (lf 8486276978811053899804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953526455) (lf 1080969471202164800) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 1130534361105285182) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 48930482233353) (lf 8634103132980131954716) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412128261) (lf 8412679184486756958292) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175128805) (lf 891789696731086860) (lf 16175128805) (lf 16175128805)) (lf 3277145)) (node (node (lf 1335331) (lf 963864884700430380) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 202317723713644) (lf 7969714098252183502870) (lf 202317723713644) (lf 202317723713644)) (lf 11543085063)) (node (node (lf 97318390243469) (lf 105559559241786) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960776315076) (lf 1130496975293464602) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056427) (lf 972878686393663536) (lf 2056427) (lf 2056427)) (lf 963875879145439256))) (node (node (node (lf 647185) (lf 85767947239452) (lf 647185) (lf 647185)) (node (lf 1564735) (lf 7896161336625625464904) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 792708304429285384) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 18143888236565) (lf 8412535047308448284716) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 8855473099850629562452) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030211084331) (lf 7969687071156861091852) (lf 61030211084331) (lf 61030211084331)) (lf 3424613)) (node (node (lf 125905692565667) (lf 8855473077860397006892) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551661581) (lf 1130514566271811592) (lf 59928551661581) (lf 59928551661581)) (node (lf 974931) (lf 7010528447911373914144) (lf 974931) (lf 974931)) (lf 786443)) (node (node (lf 1958079) (lf 1053958868151468090) (lf 1958079) (lf 1958079)) (node (lf 1108004270019068054) (lf 1130514567882424352) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17248952513) (lf 954875276826345496))))))
set_option maxRecDepth 524288 in
private def p27716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dc5b98057010e18ac31886070c1e19bc35e87190c16295c0df8b7d16c9295e01d8e8900ae021c31586070cde058452b4b7d9dfe015c0178ea104123adc5bf85030a9613042618b7d068601d4193837b05620da2750c16100ae295e2ef85970b1e06c42818b7f1dba392426184dd1301182e0b0805703763a540d885031d6e2dfa301c5df1872392461b409d82aa3a2477d8ef71df63bb42ef829b03ee055c07e86030c163a540378e9b06ea0274750809116e62dac71d8503041a295a750cea31e0d02767518beb17a62dfc04e80911d59180e03f8083073e0e941d18edd1dca180c3108c6b0bbe0dd45cf837b003a0182305c29b051a08dc0fb803b0bbe3a841af83791dce005c07d8ea3010e18b43058663033a2dcc76e816109860642750cea1033a2dfa750c0fd05360a3411b81f71dda00ec02c8f051d363a842818edf1e0f06745b48b6b013a3ab276fc5df01222dac71d820712c93ab601d80870c5606743038b6b0c9638ec0784ea197963ab476f8ea09e0b016401d8f01010e18ac31686070c1619bc31f8f0717963ab47824f0780b20584281819d036206fc5b24f0597962edc5b98f03819e02f2780c091011a2d9277fc199033a2dba605c1c7037e302a77dcefb0536055c0238ec51dfb003c07d4efb808e00ac0cc8bf09ddb093473e828d051e07dc7768093011a3b8c7408b8c9ddb39e47518eed018a003c0238ef9833a2dca30ec72d0c393bb67768e79018a003c0238ef5833a2daa776ce790be6177c062800f002e011c1bc81211dca180c32d8ef71dda06745b34eed9dea3bb277bc19d16d93bd62ef80ff01b22dfc2818e3b11a13bb60ce8b6d01fe053a772c03b0c52021c1cf83a3033a3b762ef8b7f1c922df20aace8903f605541268e7d03ee305c0628e7917ba2fcc2f985df002e0de45da8121184e03fc28188d1089a30aa0aac1fb1dba3bb45e48155027230aa76ec05703ee305a0aac1fb179200e47448ef3010e18a431686030c16196c31f81f7182e055476e8bf282ab3bd477280390bbe02f405f8237051a0a3c0aa8c2b07d211c46128b2d1c92140c6134ef5819a2ed2779c5df073e0e8c778cc271c923092777c039010e3a9c0604eed812202345b88e8117253b9604a809d1dc93bae1f48c2a9dd31d3c3464ee78122023475b8b649dcb03ec5ee4b9f8bbe39241ba838b173d3b8e049809116d93a8602c8ea117be021c31586070c9603c4770c44d18793b7e0fb809317ea3b7614d815a9db704ac0988bd8971f06f45c74ed98bbe274276bcc270986318a76ac73f0c453b4e75b8b929da3177c5ee8beb098639245f44e238b1a17b471187289d0b163474286fa9d9f00bc0384ecd868a3b1a765c73f0cdd3b26314873d0c413b1e0248ec58be600a40924ec3873e0e8c6314ec18c163afe31680869d7b021c18c862d1d771cb43594eb9807600f46124eb78bbe3a0a75ace9b17f53ace2ef839f07463ac66258e4918913abe7248c649d5b025404e80fb17bd3a9675280869d57166c1184ea98e5a18fa753c63f0e5a18b2752c631042a1a0630786809d47015402b8bde9d432f7c0988bca8c771cf431d4e77810e39dc30c4e9f8e2e193a74ec24b05193a6e08b80f69d3307c474a4e978e7e192a74ac5f103ee079a357c73d0d5d1b06325860d8e7e18aa002c0f10c96193c303860d0c561b04043800506cd3a4e049814f010e39dc32d4e91833a30b2747c6410e2e1992746c14f015a1974745c73f0c6d3a260fd81f1185a31440ce8199170e3054743c02b008d3a163a787289d070e2c1ba4e818052011a386c7450e1939fe12680c49cfb093473dc29b051939e604f80fa9cef1cf43144e758bbe0e841ce872398ce392463646138c261c8a739c02d069d39c6179868b88d60f5a30bc6170d1539be21b85d49cdb05b40b785a28b930f3c36a85c90c2b185439c469b8d360a52088c0ed0221395e72b868c8c231ccc308869f052539761118230890f17b42438e5d0e8516e62dc82610ba939ae0b4801a9cd3059c017818a9ccf0eec21b83d89ccb0eec731c46d07b1398634d8e5f8e9e1a0a72ec7450de1396e0a382949cb3184434f46558caa1b4639a86d08c8f185432346e18e9e1b8272bc74f0e5d395636686d98e9e1b62729c5b3082a02ec1f542138426052414b4e518b8a120c727c7330e6a1bca726c00f002e0c1a725c2c306e1392616183788d2b1cf434a4e478d6a391638b864089a70c9c265c4cb09a6168a721c5a7096a05ae2f686ff0e6a1d1a0b4c16902d6168a720c35900910d4e1a980489c7f0d6c0254e3d8a8217e2201c5df14390ff6201859307f938ee5bf844d170938d615e8e349c730cf471bc2bb064d0d3e1a780489c6b0e1c1b84e33868a0ec2718c3c107861684716822e9c5f17b414987430e8a1a72716c1890302006a715c5af085a1722714c5411c4f1664712c46f0bf1388e3a787409c4316942e384af1c3f1cc437ec7450df938760e68e1b8bda19ec39287489c33176c22d836108a5385e2d082309c2b115c2284e138b4a16b420d85c881eb029c07a4e118b4a10a42e54e0f8b4a16bc2e44e0d84f609f44974e0b914209e44314e09877a0efc00d4e078a4e082c2b1426b8bba0884140827304d5381622b85db08e20ee42274e038a4a11841c04e018416149c0e64dff831e06822e2c5a50b89) (q (ReplayFast.packedGroup 6 0x8f626186c0847308f411c8e2297e3140c5054bd98a062cb2395c7450e5616325e8c2810fb12f1661f867118292ece02b805300b22e5c5d8ceb718712eb600f8bb49757177c77246c186660c62339c3a51ce9193e622823b17990d8e1b18eaa8c1b0034043860d0c09182631881af0dd619ca1b1c6c1033a0d8c3048bfb01b22ee2304c6c106c6182432780d91df62ef41268bd08c9f07c45fe46098d820d8c0cd80430be6193c06e80d9178a300c5f88e790ce204845ec8bf51d9e09a475086088c9f1b041b18bb10c9e19c436083630be6034c5d58bb71cf22eb409082691d9e3a84446467182ce3c7a327c6c103362eca1b1c19b033a00fc0208f29181a0d8c6228e7d179a033c5dc4363806e17cc2ef827f1772033c5e68e7917c204cc1b181670372076c092815886c739e45f08c2f1e4605841b1460986ae21e21b1cbb91cf22f8404c80550bbe3b24077864d0c96193c396873f0e2e18243158671001a021c0d982b106c60de46254ec981fa0562356c72d0d5930260f68c168d6f1a6435b46c1983e170c5da80cf179239e45ee80dd1852010c2f986c1172604940828357115d2fce76480868d832ed40678bc901b22fcc06e8c291e4a010402180371e5230640cf8c09005e39f46108e7917ba04cc36081bb030a3cac0ad4f2d8c56021a795ce7917ba0154147825f01960f841fa8c2518560e840438ea50c5a157439684f30d66130418d46c19cf22f7473e8c21026601542ef807101fa056c12f80c5019600541fa81b9184a30ac60b83a104d2021c36080ee9e530a7c0ad4f27803e00dc04780ff008a18dc0564f258132025c5ee8e7917913c8e617826918893c8677c82969e3f177c0eb81b8978b033c5e24f1d8c3a189278bc457077211c42284f0d88e22cda76cc1a11cb319ac39b473384f2081414b46cf9db22d8473c809d0be6166c2ef8599143a3c3409e80fb1d36005400782310d0608cc1308a6f108a2d7413980430b4a2a8c72c89850316081414b869d0d3e1d1439a86cf0e663c5c1ee8b05084e172a78bc5a50bbe2cb416782f7160a0edc22c8427079939662ef8a1d04e604f42cd858f0be23a6412e818d03ea079c10181a1052e39643344f158be23c4e0f581ed03d11a3e3a2868e978b03645e24f0d96c2177c4228e791df639e45e280cf17613bee06c80d317552d865b08bac9def19cc37586269d9f077c7674b619db22f6c7898b610bbe3bdc4224ef99e121a7a77bc0d902b62f6276cc59b17c705dc1194bcf9d8a011a5b0c09d0d07166c12f8230813b166c341809d175a3c3406c8f1b16d5027604e86830bbe274473c8b61175603ec0078f0d008e3c5a5e3c5c7177717b439887450e852d8611d85df16c22ed4066884496c317bc77b8efb04fe04f40f782ac8cd71c943354683813a3bdc77d827f0bde3b6434182ad17b239e45e2823b03de2fca341c09d1dee3bec2f88683175a39e474d8bab171208ec5dd8bb5053e07d45dc8b61176d1a0e04e8ef71df61a0c73c80fb1d36005400780471e1a2f1c14f8b77019e2f3a5e3c5f10bbe2f8c5b48bcd033a067c0218bc9178e2a8c0fa819709c6079c0c54be38be2033c11d8b6516ea2dc40fa8b7316c3079c0df8ef88d0717cc2ef85990d062c141ec8f1d1e291a0e04e84031dee3bec5f18f0d053e2f845b082210be6166c2ef80ab11d608cc131812516ba00bc59f85af1c56011c3978b6b0e9e0674067868304853c7678685f30b36177c2cc83dd086a2a8c1198043006638fc5b54f159e1a032c78a80bb17853c6e023802b04653c660078029024e03e278ac5df163d3c2e38b862e9e0b0c8420245c98b4a0edc21384590b91185630a86d49ddb393c2424bd185320a3204ec09d08051b8e2cd8232813b177c04e89d082ab055460c468d8e8a1b8a04ec68d0bbe29bc2ef859b1d5621141198f15013a2f445de8f0b019e00ac5bc409d9cf217cc14d829901f603dc007812703fe011c02d8f0501723bb404e8b749e0b2f147828f1781b22da278acbe5175a0a6c5ec80d91e273a1c5b54f11841e0a4a346c5d704e63b64110826d0d1a1d3c377828f051a31545e880b50b1e177c2cc82651e1a02ec5968b1f07fe10dc2038b05167e1164787c14d09153c362ef88449e17033c71f8b788d371a343a7869a9e131cd43994f078c62021a5e8cbe51cf22f42782cbab1cf22eb25e7cbcf1cf22f8a77fc7450d9d3bde1478ef708053bee2ef8ef713c93be62ef89849def177c76c828114dd3bd62ef81b91de3005407d4eed81a6033c5d88e9b17113b7e0c582328c6f18dc39f861a981f2f7c2818bea981707ec6058c1f033206746078e8716ed38ee71d8b6a9817302c76f4ee587420e747784edf83fe055276dc19f18113a867508edb171203fc5c54edb821204045d64ea197622f640828b8c981707fc5be8c0b1d4203ec756c00f008d3a86023800f1d8a3a8473f8eda9d430a6c0ab4c0b8bbe26145be8e8903ee3a847568edf18153b6e76d8bc302522f1276fcb7d1d4239e477a81291ded3ab65fa812902562f7c73c8bca9d432df474481f71cfa3be4605c503033a177c5b48b7f02620de45b58b8f802e03ea5bec2030139295e6058b8f172d0276305809c8c1f00ac720460b86b6013a303c345009d02767448155033a02741cf83a31db902767448155013a0674049803b03f6) (ReplayFast.packedGroup 6 0x15401b8c45026630d4043862f0c621c5c37586e90e3214046248c4518a204cc0328c4f18bf11f41f08c290aba153c1a184c1065530a61a183b08a03000c61a80650a0207d46144c358006019461a4c3b8bbe3ac20aac19d02a930d60fc8c288a030c442c7859709ba30642808c5098533c8c5064c09989e0fa45e6400383de000a5f8c5df18ca30f46378e4904d22fc4635428980ca01546378c3d051231ac5d8c2b706d92e7e099813518b9198e0328f42800707c400180650bbe07cc2eb820118b2392462d81ed173d08062eb86631841000e032820100050d8e11d89c08403177c0f9867318de0e8c1cf8f251761000e0328003141a09a460440038266015401b81f3010e18bc38b86e90c561cfc35e86290e7a186403282011e860c441b1800303da180a1b1c1ed1879000e099806508fa11ec0f68003065e300a001c3e100ca015454a800306ce0dec1a083af187613c42098b3080072a5401b82b100060cb402284e906c62cc2100c0650b2e163c26e82011761308e615847d16560f8c18a8c2906ae2a52100c50100ca3d0c10046638b2e163c188866297b31cfc35e4bc5808620b25d8ca0d04d207b461b4b9f97b230ca331c4dd0a03130c595444b810e3a9c05f44498bbe0de2142c23b132d08e60ce8ec8840330fc0fa8c2d03362f12032cf5500ca0a1411c828918ba08042254289889201540998288889302247a3428998de177c7248c65074600dc04386290e7a18841448c4f1d6e08f45d342898bbe39241448c6f18ca0e8c01b80870c5a1cb4359866303de31bc63283a3006e30ac0b084c303220c6c11b823b07c2032c5ea423980ca30f40fa82388513177c7248c65066638d463042859eaa01946378c6b050a024462781f118ba07b4144428580ca31ac1428c5d0892112e0fd8c2a88930194100c1f104010a167aa806518de0a140fa82899e7e30f2142cf5500ca31bc1cf8055026600dc043862b0e7e19bc6158285187a140c134816103650a160328239985607b4100c19d189d01967aa823900ca08041428289011207ec772428980ca3d5411c8201050a19cc09a8055006e177c04386290e7a188414481fb188a08f4772428983de0802142c13500aa09a40f785010bbe0de415e82b1003207bc0d48e490ce600dc2f88087089218b431786310e5a1c5c37586b30d2e1c6414482851d6e079c48e8b9f0a9e112c1058c48973f08dc2608196889700dc2a7831904160ccc62344498ce600dc04386290e7a188462885df1d5e08f60df8f370895080603282391eaa080411e80891dca07c4280423d9eaa08e403282010bae177c1bc82bd05623924339813500aa00dc043862d0e5a1acc11e81f11d82308c2618154847b3d542eb80371e7a308411e8c568403177c2c78e490b2e13740d48673026a015401b827f04d20804224808701122e7c7578a1b09863b4a224c58f0b2e137409a85df0892286c50e85450aea287a224c62f0e2e1a5c2c7859709ba1124616415582aa307a224ca1b031e0a22032c065089207d40fd8c328893019422481f703da30845b1c19d1889175e7448c5e80cb08e47aa8673026a015401b85f10bbe0dd41bc837b0032004c15882bd00ca07d40f78ee1186a30bc010833301222ec4043805b0c52079c39e86210d52018c1728a570952062a032c2390bbe0de400c844903da06e403285019d6e3d6a032c1bb1eaa163c2ef82391c920de400b8673026a015401b8599010e18bc38b86971d6e01941448237142a11c450384ff818a1012032c055006e021c314873d0c42177c1ba837b01da01945c9819d173511267aa8c3f089202245d8444b803a018a224cf550ce6015409a8037010e18a439e86210b1e177c11c8e490b2e13747708c170986286c0768bb1003a3cdc0304239889a08e462d81fb03e23d4a11cc44d1ec630e47aa8673026a015401b8269047207bc6258091010e18bc38b8697050a0a3c7b042399eaa11346368f63187209a4339813500aa00dc0d7808700821f620d7c44d184e05842ef8269143a140427f8b630892112c09a80550bae18ac317873f0e2e19bc34b81af05120a1413c82389ecb0f840654f63889a07b462581f51ea13d86148815b17fd3d7e63685970b1e137476b8a1a9eab3d540f981fd189e3d760ce8c2a9eab07f40f9844d026a01542ef8f551c920dd475b838706f20ac47ad85670bbe156c2608c231d8330940ce8c48984700dc1d08ec118453d6e04880891735308e01b86b306320ccc611819d188d3d666178f57833a305a7aac1fd03e63d4e6258f51833a309a767c1bf1d9d3d3e18b83e1018d3d360de8c0a9e97135c1954f4998de0fa45eb4f3b8b32163c18884051e753d1e75b8ba69dcb31745ce844d1dc92ec661e8b97089a2ec27a2c34107553d0e1348a0c9e83051441646338c66021a79fc2690bbe3caa391cc6f089a177c3914f3d8bbe316462e8e49089a316a770cee10c053cee5e58c3d07d22c3a79cca0d04d22f2c61e83e908f93cde1bd83749e6b033c05f4f338d9e3cc66078bee86db140c1b64f2f889a234a795c50314393c967248c6a9e3f08145394ec39d86319c1cd8c6c9df718a40434ee59d6e316a767c29104d22422764c4cf18913abe75b8ba89cfb3abc6354e7585222962711cbdd033a2f82338c67103362f6a601c57507611b0661c844d1655))) (q (q (ReplayFast.packedGroup 6 0x8e60f9800316e62f7c61e86070b2e163c61b84dd0d7a1b0205ec029009501460168050800702f40fd80030bbe14043014003817a07ec00186cf047202f40fb81ff0c9e3a247ac85031ea1180e320823983e202f600185df04722f9407d80170cca000c11c86cf017a30840fa8c330a0607f42eb40bd817a2d8c11cc0bd000608e431f81f503fa05542ef8e490006180c2ef86630a02000c01b8be117863a8c5f780910746021c316872d0d66112415882bd17ce0ccc18b83e917d9198e00180371cf22f847518bef01220e8c043862d0e5a1acc224801705620af45f383331e9d18fe05e82390bbe1904280c0fb0513005c1bc423980061b3c11c828903ea2eac73c8a9104720a240fa8bab01f6025400b80bd171639e428080370cc6318c5e98bbf1872007c06780570c7e021c3398c6a8c7f00dc314862d0e7a1cb430c863f0cdd198e11c828903ea2eac07d8095002e02f45c58e790a0200dc02c8663010e0e741cf8c6e8cc7000c36781f50ce200dc314862d0e7a1cb430c863f0cc6140c61b8bb7003e033c337c045017e0cbc1f083248cc718b4396863f0c521cf430c80371782319c00f80cf008a02fc19783e109ae0ca2144c00302aa02f428082891ea230ea144c239017a190433181a90cde08f41cf82888cdf3bd40dd805901f6025407b80fd171639e401b80870c5218b439e872d0c4218fc337819d175a017c5c981db1db519be01b8bcd177220ac60c4663963a1c9a280c239017a000c367850103ea2eac73c8b8b15222eac07d80951cf20c4476180030d9e00dc3378059010e18b4396863f0ce2198c2818f491e6a2f02331c037176e198c61e467192c62f5a337c03718722f4c5df8c6b00ae033c1f4844a8c9f312c617850318a114060018155047202f43208e79171603ec04a83111d8600dc32780870c5a1cb431f8b29047202f43208e7901f602545c583111d860674280464f8b32163c18884050b2e137402c8c6d17a631ac76b83e90eed1406625864f179a302402c8eee847307f40018155017a19bc3208e7901f6005c11c8c25099e140211cc0bd0cde190473c8b8b01f6025400b819d047114062c78599064e0cb41a083fe847302f46258c490c9e2f3428080591dde08e41f0832c8cdf07f43378b8f017a2e2c0fc86711ea52e3e00181549717023c0488eb51eb519c615b839b00b203ec04a8e79006e021c315862d0e7e1cb4302863f1eb219c4594cbc9176a3bac79a467181f6025401b8161001a007c0ce8bb88cdf07f405e86418006388a05ec0030d9e177c0f980bd17ca175c07d80170c82140c332c37918b5190605e81ed186502f60f780030bbe19bc05e8e490c070de45c78be8817b19bc0f9859b0b1e19c473c825d03da03ec04a8e7900061b3c01b81550e4e2c743018c2717a62efc0b0823b019e265c05e81ad0c82241c38b82170cca274c2a28190963b03ec04a8e7900061b3c01b8059073e140c60b8bb71796033c11d80bd0c821c5c3178087011e02245fa8e9b172d1c9e001815501f6025473c8037187e31bc59480570ce6190438b862f0e4e021a337c58f03e6165c18884dd000600dc2ef81550cde0d7c1bc801705620af407d8be717de3b4419983a306321e14359872d0c5a021c0448eb7171519be2c781f30b2e0c4426e80030d9e166c2cc8ec3176239e412e840503da19bc02b8bd50a063b5c6358b1d17a52f5607d80951cf2000c0aa8bd71e9230b411d8eef0e4f023c0448726976307b45d5c0031e652c761f48b1c8cdf163c2cb831109ba1af4337467180061b3c5f78bdd0ce2303a594c03717ae2f044158c2c952304dc5eb8bd312c7140c5e5482b84763c0a393cc071d362ea235ecc3f0986305a337cc17179608ec4e7466387d23cd2325c6af0c31055609b813b17aa39e45f640658e4e002e35386a5052d000e0328003008220b2001c003001605543258e8903f608f40ce8ef28c9707fc0aa450198960e74627415580ca05547a185008c630a444ee4501801614043398c5c8a0307f42808f5d186914060058c35033a2eaa1b6c1bf121d0556005800302aa19cc11e828907460e7c1b5c5df1cf90a2661f81f51d2108f67598c5082ab002c0fc81550c060e7461e4155874230f2005c0030a02002c11e81fb02a908f60ff800b8a02019402a80370bbe2e7c043862b0e7e192c33786bd10560a2411e8f430bae31647248c5b0a060db41b5800900160dec07881b101fa06ec0df8077173908f6144882b173e015401b8501010e18ac39f86bd0c521cf431080650bbe18c42eb8bb118b63adc11e8b9c8c63198c144c82b173e015401b863103ea021c31787170dd230cc6188289186e258c504c3431e95258e03283e108fa2fc2144c63103ea30cc4158b9f00aa00dc043862f0e2e1ba4315873f0d7a01944b18f3905123d9423e496383ea094479d482b83fa18c65048b9f00aa00dc41580870c621bac38c862f0e2e1ba40328963185a309462f8c2a94130194415858f0b2e0c4426e8b9f00aa00dc043862f0e2e1ba46118963833a1402415c5011056198c0ce8c20905714040fc8f568a03000c03285df0a0231846288963189230ec0fb8c2f0a060d0c54880431055258e0fd8c1918a2165c2c785f10bbe0c4426184dd1652282463281a90a0606b462589631d6e079a632c1f7185d31860ff85018006) (ReplayFast.packedGroup 6 0x1774137426d8bba09b22e5c5a50b950f362d483cc8def383470546ed84f2380225ac5a7096912b62d384ac895f169c25746eb8e6a1c2236dc7350db51a1e39a86868cd31cd433446e98e6a1bfa331c7450cc51b163a286c48cef1d1433b46538e8a194a31cc72d0c711b7e39e8efa8d771cf438a46a78e7a1aea352c6a70d491a4e35386928cfb1a9c33e466d8d4e19b232cc6a70cb1192635386488dab1be437b46cf8df21b52365c6f90d95195e37c86568d931c9438846c18e4a1c2a35ec7250d911ae639286b88d671c94380458d8e9e1632355c74f0e0d1a6634c871a8d2f1a64376467b8dd61c62339c7170dd119c638b86de801b1cfc006466f8e7e1aaa2f6c74d0bd919963a585ec8cc71d0c2f646618e8217b232dc7490bd918163a385ec8b1b1ca42c6400d8c0a0032077c12901dd193e2ed8f168c8311b4733463f8b6e39ba288c5df0a2114562ef85148a27177c28945178bbe145a287c5df0a1d048e1af812282ab04cc0aa463180063b72317c2c3064918b6015804a86a700b41a9462b80062e1a314c0031709188e0018b828c13000c5bf460380062dea23dc00316e90db60018b7286d7000c5b7436580062db21b1c00316d10d3e0018b66850b000c5b2423980062daa100c00316f103be02a809901fe03ba0d7c4a30035053e392867a824707c4043c2390246000c0a780fb001e011c5bf8b7900b203dc07e8e9b1cf2000c5ba8b691e022d945b38039026e008c0d7805f0c461cfc3158086835f000c0dd81bf1dea2dca0a7c123000608040918003050a08e409181af1cf2000c5ba8ee316d22db409b829116ce03340018e7916d200e402c80f701fa053c33087170c5e021e043839d17090a160d78b7e847307bc0f681231cf2166c2c7825d01f6003c0738239013908f60018b768473011c0018b7f16e6140c0f98b8684032de40d7c5f31e32011a091c12303ea06bc0fe864e835f080409181ef188a000c5bc81f51866316c2f985f11d0e011c60881e500523b1401681bd177a2e740d78c56840308042cd8f1a8403048c0fa8238835f0e64082837d10a5054e001829f16ed05260b2818a8247048c5ee81af17c2000c5b581991d0e2f6a091c1af02463084622800316f23a1c0cc8c10824705240ad8122829306bc001814916fe309c6258e870332304a0a4c5ef035e0aa4147836300060d3c0a4820116e230ac226877b1d02054a100c149051e00ec0a98e8104be0a142cd85df018a00540dc81db0465054e1cf8153026601542f885df047a3a1c0f58201037108f60018e3b170a3c04043862f0e2e1a5c374828708fa08dc1f080cb050905260a98003170e3a1c0a441538006177c5ba8e8702a600440148f150371054e0018e3f16e9052661681991829048e2f781af055a0d8c0918c2718962ffc01d8291012631ac0018b7f17fe04cc02a8673010e29644f5862901da1cf4452865b1d8a054c2408e4118d1048e0d78363047a17bc0d782ad06c6048c740800316da38ec73a41238bde0ab42f9812306ca0a443b6814886cb17cc0918c051d423cba0a4c29106d60e7c0a48365174d0dae6378ba9089a040444b423d8bde0ab460c8bfb047a00ec6278149826601542268a59105a05340a4847b010e3c2c3744365820222921b1c1f9069f06bc001834f16fe30e41348e811872312c2f881e7174a06fc48e434f835e0dac301834f06c63a04001862d17090d8e13481af026601542f885df03ce0db41b181bf011a243c3ad8917089a0d94615808702c218221b6c0031c760db45b2434f84d2000c2f8859916ea313c2268e8703ca303448781c1173600a403a8049069e39047388bb9188e31341e589f88c07000c5b98bcf02b1175e317808686d717bc0d782ad06d63a042f985f103ce048c2eb82690c0618c42268c051d9e2e9a318c9dd121e0a440df8b8c8c072fec5cd8c4f0202113443f45d7985e2e5c5fa8c3d02020a44226889686d7000c5b98b7516da38ec134863086c717c40f38b9b174e11344878e8714ad0a160018b7116d238ec1b14239800638ec7a18b72835f07b40d742018022011a031cbf300c506be0d78b9f02aa2f920d7c0030be2177c0d781f30c9e08e4100828516f2316c2eb850318aa0dac1a2804b005600a47628ea103d230445ce81c110c10dae14f8bcf02ad0a162cd858f04ba09a41b58c27050a2f4a1b5c59b0b1e0974301836b04763cfc5eb460384d2177c4c88995089a140c6374201847207cc327858f0006165c2ef84dd0c0608045bc46038b1e07cc2cb84dd0472193c2cd81af04ba09a43018c2717a631b476b823b1325180e11c81f30c06193a1b5cf3f185908e60f9864f0b36163c0d7825d1866305c5e5823b04720c4477089c08473165c2c78c3709ba1af44e741af847207cc32786410cc606bc31f8ecd02ad06be11c81f30c9e198c18886410bbe06bc62d8bfd1e7a175c28183451d8e02f44688101173906be188864f1d46199479f8c2717fe0dac01d86731e8606bc1a28087017a022c5d2466586221c8c7a1463f8b36163c31f46638b1e165c26e86410bbe198c100cc5b184231642eb82010986140c50c80ed179e2392331c2691ebe180e13485df1e56180c637464f9e622d82320c0030bbe2de45bf8b8704d2140c71d8a0a8c7f0a7c12b8ead018918b622680031e862de2301c44d1e85)) (q (ReplayFast.packedGroup 6 0x3c0e2e984fa8c2318442e546658cca122a77dc10901fe33fa77cc53d1c493bde09c83e9017d3bce1ca87429ddf042404580608c9b18e43264eeb821219723a4c02301161d22772c59d07b93b8e1d585d31dc3111c2228edd88d60eec1ee4edb9c4e11bc1ee4ed78e6e172a769c1ad04d53b4630a85ca9d9f16842ca84049d9b16b42e24ec9828e122a763c53b0bf13b167a6836c8c13048c3044c3d88b230f2761c5c50b1a1cba760c6b51d76391475f8007017d3ad6248851d095d3ace27d84f9092a12fa758c48f095935c62358ba68e9304243a44d079d6235c40828d069d63042407f8cfa99230eec2358b8698f711b41ee4c75856e0d9a639cc7318fa31c40808c7a98e731cc63a8105192131ce08480ff18e51d260308749015d31962958c649d5f086c15740b7817202dc3064b6596ca0182756c3b507993a9e1078296991306640cd8caa98ff32240688c7e9abb03346454d3d9a7a034c06c8d309a7b34f40678d5c9d4706740cd8da2977f14fc0c28bbf045d3a862ce85a102e93a461598331062d3a2600980190d7f38241ed46ad8d5a1afa73ec38d0ceb0af41b842cb8596168a2a5c1370181081e02c850302c2081c0d886751d961a6479682110a95081e10482071896152a73ac14d1cdf2dec2e54e558e621bf42564e3b8776388e2df85a29c1714a47054e1585b6383624884ac9c170b5c2564e0187021b2c3814deb844e08ca385c4610e16380a6f4c545092614126f3c54100de079a6d7c2eb05f6006a684c52b04f205ec10281d498df00c403c4c6d993a36dc1998db898d736b46dd85031b8131a6374872098cf1694214846316ed30ee23380ab187531960bd84b498c715d41574c2588723092630c6cf0799317e29b85f898bb1b542454c5b88be122a62cc5af1c41315e39885c6989f0514216848a989b17dc0f34c4b8cf63c1a624c2091787171c5e18736988f16841194bc78b4a2f1a622c361089d30fe2108c3d876e0f3a61dc3b5081e0f3a61cc4670b6602ec20780ab07d639541e74c37835a0d846e98d65047636ba61ac65b0c26157a619c65b0d6612b2618c491095d30be2cf8232985716bc6154c2d8d1e1a12615c2410b8a185e30b873a984f18541e74c258b6e1752611c6130cb51b463688604977b2ef41e64c218dfa198c2c184ae983304146844173806201d20b8c17102e6168a60bce05082611c460ac68d0de21212609c0571e0d1b7e02c839d0dbd3046046809318e9303e2ba83ac981b148c5eb4c09896a301e70f85c6896712442594c0580661d325ffc5a51c1e09e45dd4bfd8ac22fee309873697eb338c06b8cca8a2f145c299837097e7067466946658daa199239ac0270e692fc67248e4b17db14cc2884637866e0f2c0228637015d029605280fa889700e42254be78066006a5f2c49f0b7a168a5f0c4bf0a7a14fc03c4bdb88de01bc0934bd7891e12ba5eac5fd0bf12f4e2c785f8979f14bc2fc4bcd85860c9a5e5c6e90e1d0c3e2fd85f8860b0c14009830e9793196c5e1c6130ac52f06018838d057a0c1a5dfc59f097d2ef636786649773115c2424b6b8a3a2daa5dbceff0dfa12b42c383cc976b06141194bb18b7e101212cc5bf04b12eb617b8bab87760f6a5d4c2f707bd2e9e1dd83d8973b0bf425f4b9b892e143a32bc6570cc92e4e3788482971f1b3c39c85c48da31b441e74b8d8bfe17e25c5c52507052e1e17e83dc970b126c24c801a96e3118c5b84b83883e049c5bfc13d09152da622c8b6896f73be414a41d1841607425bcc4550bf12dde5dd85c48dcf1af43734b7580b2014c1c14b6b80b2015c5b54b739e121c3a5b8c05500a62dbe13d8b6d828e044a5b5c4910a112da61db845296cf00c40394b659daa1ac25b1c49d0a1d2d86046837d004a018a594cb291bd60cdc6f34b2986660cd46f44b1d805201ca548c09f01e5295e2a08398943302940794a0b83160894118474b8a621d2a4fcc359009d06be25281ae93bb129c2d1499588da17e24c9c2c7058a168a2bbc11d0aee264615285f88aef04742fc8577043a01bc1d7496387760f5a394c1e10e51243e1db844e91cb088c11748d19e3a018243fc5330a2920ae73082928ae315dc2b885f88ef714e42fc477788d617e23b6c435077639c23adc2b3062d1d3e0638017064919760a880611daa19723a6c2bf06151d2e24b85148e9318e43124715812604240118714815b0264056474788d60f6238ac1bf0e291d162e982648e8715cc2b685f883c7078c2fc474180320c2239fc16903151cf61f480c08e6b0f2c057472d8cf6153238cc71901891ca61cb80748e4f1a942f647258a46198a391c2bb067e0c2a38dc5330bf11c6605082308e2f0e4c03a471580be3bdc0d847118bda1a9414a42bf85820afc2d1470b8d961992384c3b705aa0f32383c5d309f1001602c800480c7014c031470181323c9a37fc0031c75011601b80448a13176428445078bb2141a282c5d90a09113e2ed844e8963169c25844b38b4e12ca033c05300cd06c602b81b081e301540784319807a0c6202fc05300bd0da602c8368862f00f418b431d807a0c7218dc03d0635064601d8190818300e406040bf807202fa1b3c05906cd0186029806087a316a41e843cf8b520f3a0d9c0570365171e2d285c688a7176c22944518bb6114237cc5db1c2909c62ee827084df) (ReplayFast.packedGroup 6 0xfae1dc83eaa07700cc39f50398cee1a727b4cf691e151a9e35386209daf1acc76b4c5989223162618c17b1862172a4abc52b0a3a255a81bc5c51863387c618481f884e103440f50358dfa2f8c61843eb8b6602ec1f5503384ca08c21f5c47107d540c621d8a9488a30b7481843eb87d61142818c2db14f137fe382866d1bfd12ce7b484b2a05f010c0d3502d964a1164579502b80d63c72814c45f08ae2b9a813c46f2041409616d8ab2982b115c20a8c151c0935a60678d6892eb25d428d85210a3a25da811cb2f0c9e2c82810c539061d407e2ec816b1c19407633e8704a02b40542b1406580ca158a634cc690ac5406e24985b10a8a1b960c784c487d71b941f548c386c20e02459c8b31185406616e8f0b1ed212d280bc2dd1f45405630986a0a02708146ff5011878238b2807c20f1e794036107891ea0170d7c804c3c1063e0b32803c42d1ff92e4e22b8b93089d401613c814d1f1b3e342f6500384121582800c3c10b453ffe70789c89ffb082479e4f6b86be3daa7fdce8b0d613fe61308e5c9fef1b842284ff5945e09e449f4ff3831208ca7f4cfe91fe300c4092471d877211c4729420b84161582355c6ab0e393fbe2ec8b5c9fdb053414b4fa795723e9a7f5c3b706c2107416a83cd07021af436946f9876e1be27f4c07502493f9e1db8e18860f004400c8306977b15fc5de4ad38bb22b4a7f2cfe50a3e14844a24fe5957e14b44b64fe3883e108c21387f49fc339241fd4af195e610a45434a8d95e610b440d4a8b84120732540ca8114892a161028292950310a45114a7f95022a3453f8a8495032a045458fe095032b74578841715012a2e206842315153f8654b840b16292a16571841115093f7e2d785ab139d141e24985450a0d3f7622283d69fb710b420984290fe13f667ec841b085e2a2a7ecc7f5082e207a7ebc15b02413f562d685af13713f4e33086e11c313f467e8851f0a4225427e8c9850a5a2b524c1c9830a42146c4c44fcf88e22e4c702494b9296147c290851b12993e3e2158f8e9f9b0eec21b83d69f97039c2294ad38bb62cb24c1cb5b0a4e26124a5c94b15a614b44c148b988c6118445c4b49857a0dda4a5c5250a4e252a372c6db0dc925d65a485270a4625d27e4c5af13a12d265a4852b1305237e46f852b10c13f1e1dc844e9f8b16f425085a29f8316742c98fc09f873f0c22b846115753f0e562845b1649225e44b845711313f060ca84dc9f7f16945bb4fbd859e0f727ddc3d71f730b3c6034fb79c3e17127dac5af1e453ece2dd85a29f5f1474290885c916b3ebc230846311693ec67d88a3508d222627d8c46108c622427d7cabd08d223527d6cfad158a11a446e4fad88c2118c45f4fab966e11845674fa980660f727d3cae708b62aca603c51d180e38327d2c52b0cc53e8e7068c6198c21c0a7bdcf7b0b893e8629482dd17793e7e20e82db07993e76374869e9f3700cc1854f9985ba2eda7cbc17b1c412ae622c846508be2ae27cac90712c202ec3e24f819f021c0a7c9c6ab0e5d3e4624785ab1c413e3e0a686649f1b1a943994bbd8b522ef2072c6d70c9203927c5c5ab0b8d3e26017807885970b241654ac9883e2c42459c51d1165230e461852b0a52252a461c9750a5a2b22459c5210a3e251a458c8b31f1222c423088c29f13118c2348aac9167119422f846711653e1e01780729f0b080c0f24f838a3e147455e4f818d9e0f42790c1471e412c6659a840916310dce16183729eff0edc62b4f7d82d612ba3fbc4170fed3dee398868d1c093de60a38143105d3dde2dd84dc9eeb38241ec4eeb9dd6226a7b9c429085a1fda727ce4f0b893dc623582ff07b93dbe1408f529ceb16b473a4b938d1a2e4a7b6c5231ec92e0e20f8b830b953c8679085c49ed7039c5b44b8388de1ce436a8b8298af176424985ab0e56315a7b4c6cf0e053d9e011806297d700641bc4b738b562dcc5f54f658cc63d8e39885ca9ec3123c2918c329ebf1c3438f855e94ff104c2148a7e9ebb0f0c2d14bb18786030c5d84f5b976e1cc2377c6e10ddd172605585c89eb3393c2e54f578a8a2c027aac2f5097d3d4e5bd8e0e9ea30c040c384be9e9f148c2f64f4d841e2f22777c7310b893bae0a287e4951b107420f840915193abe209880c9ceb104c5bb4e15885a39d26f4c08b1dd535ce2d68d72822309dc0884c3f88b230fa61cc51d1c292dd61da8c388e0314945ba424781b21c020b6c16d048d30460118eee97df17fc75744b38a3a12ca5f5c51b1bd12fa60488c1097bf027c0624bdd80aa177c02c8beb1c922fa402b8bdf03ea2f740fc8bef0b2e163c7a64e2b8b4a38aa5cdc53117353d3626184dd0f093d2e2ed877c9e9310d41eb4f4782f614ac5eb46678dfa199a123c247032d3d0e0b2819696e72dcc2e24f3f8b160f3228bc5170a213cf62b18bfb0b9506460b081909df7233c13b8a069ae710341da83ec8f371e6c3cb84230f55306677d8c191ae53cee2df85bd06513ce654f82d715a13cde1ac80bc9e6b059c0c5411188ba0442799c4a100353cc615d8324899f133c19340a7814e03ea797c53309460dbc2874f2b881e105420d8af09e4f14a42564f258b56123c72a85c69e4714a47104f1d88de049a78dc4bd1e33088c1194f1788d60f7278ac11700e502c605f863d1d1602c2785c459076e0f32775c0231dd5)))) (q (q (q (ReplayFast.packedGroup 6 0xe8474850b387360adc18b40f1813204a40784637803e18da14ec29d0bf11cf609c873ca1630acc19883cb05c542be1c5807300260dc2856c4970a211c2e292870aa157118433150a986be143a853c46109054296076864ea147088411f416b82d63c9a84ecdb907d236fa84acc9d098632c2613cc270b8942361108281047d42063988eff1d5902de05b8242982f115c60b4e6b819a39aa68dc52f1a354176037905c9ea315047a84e0d8a3a38325cec53d1739303e1a18c0e8e03118438040b7807202da760c0391d8139ae0958814805700ac7354fa58b4e3e92610c5a7184141f622d8604a0cf083c7175001844e08c27f9c17709692dee5bd85c68cab11741db80ab079e19540884feb828e118c2424d6d9aaa32d40678d6c9fb714440fa84dc9ebb030c1ff4f01a0de4202762c24f0b4539d6181907c9c9b118473a4e27a12a29d26e8c5bf200136860c490889abb088c5f2425584aa168a0e6c1ad039934f669e8c931aba320249ac47b126a0a126afc4571f9d1a0e2ed85dd141905560aa8bc10d0634d60ad81269a3f0bc41de83dc9a37154c2884d0b8b763d72605c13d024d2e1e31187428ceb177c3a141c18cea374468f81c11b4919d633a81bd038e346a33acd0b037e36821b5cec506d514de0f681f30a21086610281a6830f09cc48e41558bfe0a3c34185370aba19d423685f90bbe08640dd821b0fbe3a540f38187010e07d40fc8289009a0d7c7248eb90c5603ec23d82010c620e8c5ee8f0102aa3a9210cc5ff0a6e11b42fc85df0b32013c142821908f624d40438b8706e924d60fb8c0b037e0db233ac5ff0d0614dc33a8bc10bf206142ef844704323a1c311847b050a24d40df836d02cf059c0dc4bc188de0eaa5bbc1ed0a6e125c2b485108ceb17fc34185370fbe19d42fc8447009e188c142836b126a071c10c847a8e130af400d46758a6e1a0c3ef84df08aa11bc3848447046608d42d085950b3e0894113822302da0a6c25f80c507fe29fc33a8ea31fb62f042d28b768e131a0c2ff8c631a6a097c29b846f08aa1f7c26f9069178216943844d3588de14dc24b8ea30cea12fa5e0cb0b1c9a2d12069cd5f1a8a32140698d34902b025c05f47df843607aa341c7df0bfe1a0c29b846d0bf216642cd83dd1fe608cc17e8fea8d071f7c2ff80bd0a6e2f040178185102a047422380750bf2188c71385df0b1e166c3418a7f04620ffc14d80c50512021a40ac181030a00bc2ff8537213a17e42ef836503720db4223862320ce24d440a81ad211942863e8909f883e1f3a846c5ff0a6e17e4846834f0c06036c1e587cea13b11bc03a4bc18fbe14dc5e0811d0466167c25f8c370e2d3fae0c280749abf3dfc64780d91abd3dfe06680cf192d39365ae8aa715b63fac5984c378bfe086c0f281f705592dde3848c3713151c267e88ad31fbe17143988eff0e123dfc13a8b76978314dc2ff80bd0bf2165c11e836b097e2f040438299053611ec72681209d8b07dc7624e4d9782021c2ef80fb1de2393403781b91d8906c628181b08e13280c50689ef0e1227da841c449010d1f7e84187df08da0f741ef909b8776111284cd0111c45425e13c81caa02342048084a8584f22a12847ccb51bbe06746de47dfa0d21f7c23780bd211d4256510828113a91f7e84a802f0fbe01d284ac5372106424e61784bea12316947b24e238446388a847c743088e188a3efc7df0b3e2ed23efc53721061f7a846c1850e2d30de4ea8a2116ba2b6c61b8b30a11709d413c89eaa11341fc11850878b7a41bc2d150638a5a0752816c14d0e653f6e0dc8ea38aaa2e6a64cd06319323a8c6ce4fd99fb63f620e5c205039540a6814902ca10b096c05185a2a10741ec38b50818b7e3d727bfc91d131626144ae89671302241c11085a51efd41fe1128227003541f61789072a0df08a483e471780621c5a124c2490b45315e2d28c56926b24d48335063a0de418a83ec22b003541ee0c28a80a0f315fc1e65077829a41d6230848aa0e737ac1198225003541c6562836116493fae28f8feaa0df067c0cc8c9c9ea70a041398f52a0db16fc1e1822b0b4541ae2368f74a0d32bc48334a81846a08cc111826494c306140f54a4d950228b4526841d14c12a065408423083e289a833caa7161610745a25065905a11c441350639b623a8c65445c18b82168a830c11d0bf1417e1398270a0bb11bc52b4fe381f6047a541c9d30502287a512c525178d1f7e0c284be88172a0c512842508161f7a541ca43144610643ee4a258fb6103c5124935926a108c21387b2926b24d421787b6902b205421184270ff12056541842f10292bc67f18af0a0b710bc40d480d884e21123f8d05b0fe2108c217880c8fe3416c54384270fe1416e2068417150d3fde1db84591fed416682c905b0ffa102c413505b884a103c5475059950e2b9420c881aa0af06a41af8508a0ab3f7c2e25053817635b27b6c5a71ed912ce2598f0a9fef3fdc330501da03a0752828c265045d413e59684591609381e37e871f1c0d413616b8c64962320bc20d8b10a097104c21688209ceb169473a4fd38bb2116c7e94f338b76168c24fc49f1e65412620d8838a08f109c41c50458b5e3e5a821c2ed07b92e9e1dd8ba707ba10d4820c033061240fe00c818a9f2f124428e8f969daf3b5c25750378a3a40da81ec435174d) (ReplayFast.packedGroup 6 0x58467081b119ba0acc18d8ce707460fdc3058c71006e0c6475d81f102b6336c66781ed011e04b20d8c34d070e0eb20b0ccdf0636339c1d1857507ee0adc2a583190d623b2c10e81ed037633540b081b08a970cbc1d843f78aea07bc66981f319ce130c6148cde836744f40d943f18d7619fa19fc3a3226e0cfc66a80570146338c19a81fb1e86336c1288ccb17ea0f9c09b88c0867f07d40514249892e12fa096ccd5025a44d2062c0c7018a0fc41fb8248863707cc66b81fd014509a62b3912c84770aec19f41b3a266333a0c8c53503d504ce09786de814304cc66f81b301423392051d13119a502860998cdf012a0284665823b0e7a3aa40518cd3027200e40c89135182508ee0518cd303de335c89b82370142332c09c813319be0fa400a831b032d028e8988cd70266337c1348ce7098604cc66f80a1199602540f681f119aa336c11d80a30e7909a689881f319ad06ce1d08ce4832344dc0f78cd68267028466581330366334c11d8cdb032231c40f891388367135c7e24191868a0122099c00f068604cc0268c70826704cc66b801706860c9c0ce84d719a504ce0508ccb012a005c0f781f103da334c66d8cd506860c9419383e10982152c051ce8f032102860508ce703fa334c00781f319ae06742a740a18266027c6668055014602845c48bf319ae07bc0d982690c1631c43ea84cb19bd1f56669803b07463cb4047913b199d09a60d98bf319ae07bc669803b013e33340f88cdb03da3354134813300aa3f047968fc519be130c3058c7100821f527e2c01706860c9a0d9c09f199a2fcc66b81f119b607b466a826903de334c0b080171d9606cc27e850306f233825f9d13119a6005405080a317123364128819709aa436a099c09f199a04cc66d860b03e207ec6388bf319ad3f061d28ce489b7136426d85a29e530d0c192422984523f047e242558456028c12a4e7b85660e8c19884c106321adc30f8021227a333c73d8cd3227644c466b4e7b80420acc1d1833109820c6435b861f1d7600f42038f2919ae02440228bf504a207d473d913519a93ca61988021227a3ca4667513d811e037c022513b9e52336289cc19d19ad44de048860b18e144b61ab83b0982707d466a454f9c7e31c218dc4c103ea33540fe8ce70072304c89a867b1d76153c2a8855d0a06338426b8cdf06360c7419782b3225a0eb2103c39f040d44d602b8ebe97cf0afc5f35133853e3362024c00f009144c60cc819d19a23a1c638512f870e2d22896c38719b944ae0cf8cd09cf744ac66780c5013e33340998e7b19b544ae0948bdf19990cfe19f84cea24b449441e51298f7e449e2968804a24714ac891512591c62bec50b8655164d448e2948950a24314a43da4ae9884e10b4574511f94da286c14089cea23b27345348281142d446e1f983ef0b4544664998907050224725e8c7cb17a21faa88bce0f1399445624784c69a57035c06e80df1a551f0e3db87c29d8316fc1ff430d80660c32460c44b1d82002418b48a9a22a230421288a8a22b106420788a6a2270f2c19887eea22326d45018281149d443e50389bf0502294a43cca2f04f609cc43c510d8bba27ba885c51f1fa544260a381109f670eec7d95107876e02ac1e74d3b9c1e395c1354c19983234ea882c2f71e91341e2a08e248c1b01741c240eb819e354a074c0e901d6183231ccd070c713b9629d830e973b11ac17e8ee51739440e2ec851f08d2198a7dbcfb71c19295646984631649225e44b846308ba2952880c07303d143fe13e84630cc543f629185609c3f387c25850fb812e04e405f4c098a46302236ec6af0db943e62ba84fa8c97192c8594e859d0a12b287bced518212d9e1c98b66a03f147480f50f58b5e2dea575caeb085a204a879c41f084e20c2878c41f084e20d2858c027216141968328838a1df16f412e4f779eee0c8427d50ed8a6a127428846e58b621b92875c5450abd3e16139828104d60a4c0d48f84a1d3083c873c2811c5f17741398e2ea1cb05ec75a508584b6421471d80c6839b09d40e64bb7976e3bba871c5430abd1d060088740a1c3089411743d788d60bf41eb4f019e02006a634cc690969428e0c790a28d5b16b42388e5085cb0ad41b486ad05c9437e84182bd010d31161dc8c44a1bb16bc2e34d1b893a346a7a4c3bb1e9142362a98b629adf16c40c7908c9a8b11ac1ef4d058b52119c3314cf999f2041407f8d0499f333e40848d6e8c7318e466f4d3b99c634ec0808d449a7334dc0808d408c73350c0808d38816718e405942c185820c2286dc4cd0b45436607b8238867b0cf479850d7803a0112869c00f21a509b6110826ca1ab015c02a8cf2a1a7005c18448d791ae1e940a6889ca1a3027c063432d85860cb2867d0cf14c61fac0a288a4a19f433c46e81431071433e0a681470f591c1e1a88706a19b0e9424150ad8a6242b2865c3a50aa1432601c803b0485431e29d81e4977311c45dc46158c2a3b324b8c46701560f424adc23f048604dc05f40e581ca0f423dbd0c70f7a107c3db47c392b625c421087c2a18f10b42138952a18b097c72e50c388ba430613b8662a17f097c4724b6d843617fc15646518442118c13b8b6d05021944774826ca17b1694234827b1ec93d7e7af8504a17700cc38450b987160eba85bc2770cc939b6736819687cb04e41f28814a16b)) (q (ReplayFast.packedGroup 6 0x14b487f4ccb89da055265bc51518bb07e42874c2584c2239260bc5a1077a0efc7168232982b03b41364bb9891e2baa5b9c22321312306730823e80cb051c03242498a620922390c5dd04421caa375c7210dd61b9243bc5fd04c6309237ac4131d9906ce20481b28de72a9c54c8413151d1bbe11185a28db70d5c1d446c78bfe2c82361c0db0e691996332885104e6213a332c27904ea21da32bc27d04f6249a31bc27d04ee246a30dc9930649141e2ee90c08a0b0e8424083e3062e1b74218407f8d62186c18b807f008912b61408a2e89130d0c1d543b9813218da1b0c02f02490b660d68506838718142c184ac822314a428f8b4a821b2e140c284d4820f09dc32b8110820711ac0818107021a2c8c21a83aa821b11ac21d83aa820f040c0e1846b080e041c55d8adb158a0ee4238880b028a3fe44d58e530db61bcc5dc4107820e040c0e1810d05b20d842828b450912212a282c43b15321ff4244c471028a305216cd03116610436235832f0755041e08181c3080e2cfc5968b5d086e211458f814508e21224378868d0c9e03b450e410383862b4c23584550b4a040c59f8ad5165a21140a281070de2287486185291fa204345a54107880e122a081c5a503862b4c2358455080e040c28286650b963c240838acf0a3a0b62332c4070b8a11ac5698505157616943988f09020e2b3c28e90c313ed041e2358ad308aa041c302810d1fa114161b0882d06c2147c23590710b4a115420385051382431452c827b1f1e3934363450588aa11ac83881451c56317439c410388d6070c08185050a3e2b4c22a84070cca2a6421a8b170b5a3efc13b8a148ccb070c0818ad30cca1ff456981c30206199422a8407086a20b47e788268ccb11ac282851f08aa101c0a286c30dde10d477d85a50cc91bbe203851f0dde16bc4d190c5217a28ba377c455179e27ba363ca95086a2c3a361c1450a3e11542d68c17179e2832282cabb158a29f421a8ab71016051460b410395a611ac08185050a3a3f440868ace8a0b11ac22a840705b23efc19dc27713ed0b6620385af1356424413d82d1a18a2902083c46b04fa04344a841038b4a2b4c22a84070a3e041c08182d1164e0b647a0866485b309f40868966820f147c08342d18a3e332a083c455020e0e041c182d700ba2cdc4b9810d830a322a083c5a50d8e1af4784865b04f6298c8628ffe82072b4c22a84070a3e16940818383020e15fc2e28fbf0e72043462e41078a3e041c33281011fa5041e086810709161bbc70c41038a3e169436386c30d7a3c2437086f50cb6171424581030afe38620e1cad308d6115445f88eb11a6147c1b081c311c6124416888af05ae32da168c46b117e234c1b088dd08aa101c21a8ccc8387333c477846b117e234c1b088dd038622bc21a81c99852233a0e1cccf11de169423588bf11a60d8428f87550eae23741ea84550bee101c7e788c10f5a11d423980430b963d9439887370e721b14386866b0d721b541c083830676122c16882d9011605340e188e7063a125435884bf1daa072402f41c396e6124c28285090986070c75281a4999f11ac45f88d306c2237422a8407086e33367e788ce99970b5c2488cb79c02382a0e4c46b117e234c1b08455065e05dc46988dd039223bc21b87ad0c5a233c02184710ba632da0e4c8dd080e16947088f650e621cdc362866b07061eb40e4902e991717dc73a9092990341fc84185a298e300640dc81f91e5d30a620985ad1ef5304e20f8fbe97eb0054007818a97e740742574bcf8bba09dc7df4b9388d640825c4c281028643d2590c5df179d2bae16e8f2695c7160c7104517893a004c26e81f50a2d2b760a18e6e941305ec2958205095e3b5c38286a50cda1ccc06f81a69183115c5c984830afe393a40ccf2b1032109c2168adc903f43cc57548199e562c54795842115c520262388b208fff2cdc2918b428e7b1cf441b8819081220923eacd6d0faa34c406e8c8a8fab035c0688c808e7b1cf440f880e8e7b107c75746df8ffe200c20f88088d77086c15443ad8a7615041d642c18a5e2e6c160850e87af0eec1eb467f844e2ed2283c51b0a0d153e1798d4489ab14fc25f44cd8a8642b21fbc40d03650cfe2ca859318f608cc18dc2cf1fe50c662368fdc85ff11141ec425388da0f641a58c7a83670ed416e8465079906c613c8fa48327060c119413788da01ac17f8398825b176c2d48ff6824f17d409340c5871601d40098376814714cc5b140a1825a028c0fe8ce7025a182c63880a1033e334466c834306ae0d3466f8ce319ba39ec19f40a1825a2e240508cdf09ae282419382c7018a3d0c6e8816d19b10316305912b18e1028609b80c5014204b20b2cff909ed02863058c7101422e240cf8cd119b205947a1825302c104de3058c71018a07f4673812d033e334466c8ee3067d03160fe8ce703ea335402b81fb19b604b426a84cd032604dc67081b119ba0acc06241b18362346c897413799ce335402b82b7018b13041d191370c1631c401b80a11712067c6688cd902c233741998e7b0632338c75d80c51d7e04dc6654161845a2f9a096ccd70aea30a41fb8cdf063615d4673812d07620d3466e82b30c1631c41a68cdd00420d5c671832f07460c6435b861f036504b609681ef19a504b62ba8cdf0c1631c40b08ce1036233741998cdf0aea) (ReplayFast.packedGroup 6 0x136420248279c322c5c21688269c33104c8244b1388ae386241ac5dd2275208e4118b13083620d2411c42d0826208a7ccc5df1f31075629681d4a2d3106c2068810a2cf11b481e51618bb22d2a8a3c27b1a090f061e08f32a27f01a41844cdd884e33727b7caa716ff268c2d784fb1ede2dfc88689ef153a22bc8b0913f1532118c5e385ff0a52147453e8aa308d62c8289fc8af153a16bc2d28a8708ce41a42e28bcf0e623bfc54a8fb7876e451a255c4ab0e413dbe5bf89a310f227bc4578a2f1532051c34d80ed15293a56234850696ff3dbc27d8b7f227e17fc2368b210b4a27bc54e89a3154616bc24885c50e621c841d9846d07ba0b3c7db4b7f89f63dbc4d185af221a27bc54e8a8720d22a6422f85c50e621ce489d86d5127e2dfc5b6821b0bfe2edc53e8d0700de3a5289dc2751f493dbe4d189ef145e2a6489d82731ede05343fe5165a2ae0f628b1c6011c493fc67f8806f22b145864f78277115d3f2e2378fca895b45344cc914d095a275a8a6c9ef0502268a5b1d14d16c5457e4c984d29bff37fc7a3515d88c62f1a8adc0331c1138662098e18945706b451543eb81da0faa842c3bb1e6513461ee9131077e0ef40c1817d0035132626884c92109456623683d9077e426e07d81249fe311b41ec83df077e0ef407d8ff095270f7484d8ddc951305f470447f395261fcc20d8a889fe33fc418446ad88ae1ab28abc5a1206545560bd8f47040a37fa8a9c14319cd45460a38ea6a29f09ec0a182969c3311c470c514d8c5e1372793c1771d69318612680ca976f119416e8bb70afa15fc6308f269ddf338c7774f63884e3d8a8a5c35f1dd93f2e037905d024a0d7c7e551498a56147449d4fdb893a3f6a0e6c1cd1d69451e39084ab1e1545162a0806f03d1450e2d78bc6a2833d1c0bd8205039b07343824f6399c63d8a7b0c2750c0931be1398f6080f301e4637802f049144fe54c913b885a1ff289cc2bd061144de0d785a2a26b338c38f513385ba288a266c1a90999085e10b90c297f72fec6724df58bfa17562ea85950461309e2bd8585184d37ce6f98dbd098637d2898d0f3046544b611985a118f544ae11985a107b102e605c813b185535a629a8510971b14e45c64d51884e02ac7c04d2d815634b2697cd691aa1035e06e80d71a5d441e2a2820aa1e716841ee50db8a7e265209fc13f1ba1435e64380d118f9435629a85f8a18f16ac28d854517f941f62ed907ca18701bc2a081ea80fb01f40224bb78a522eda30ac40d0c2a428e23390a282d714a4247816a9fe709cc7f950c19c2e31ea85ec5b50ba940d628e9034a16b117428342e585ca2da2851c40d1d5942660cf8ca09ec3169c7b0508d88c63efa838c27504ee2192505c033141521a6478827d10d11aae80d86ab0ac1377623683de8c2f0a0485186171f1519f62818ddc839b19f40e64cfd80a6016467e50679e3e26224c3c205041e261a7e0c5ad1f813c062e1873c9d7b38241ee4dd185663af240ccdd11e011cf640c873c9d7b00f41d18ebc820f09dc0834d5d85923572803c59d200d414e24b8cb69fff17745104ac7862a18e2560c535094a06dc28840eb81d632b245dcfff1176118c5604a7b94f62abc16d8ac696832d04446504388e22a3a486c27d121940c6585842116893b168378ec4a05f39741464a9787c23f6454b84150ff5345e02b80531a2d2fce13c852b040a05ec5f94f8188ca0b747c08aeaa0434084566852d12f140862958529129d407e2928660a03b0bd427c48c191820a5232ac14508421952616c5a70a46141a415c281105635ba368cff3185a35ba096c5a7203d041e1db80ed0bba04b43688481020d1a6e140869b1fe5406620f8c3c9f3341bc00d84a51c75394e2948e529b5336a46ef81991b793b467688f98914f109c21788a69a67320c06b8d3298f3035463c50178a4a148c56740a9818602a2808c033097a1c8a5a0cb4111491c461408710a00f02a424f4fff88c211a446d4ff796be083c53a4ff3850209b25a0c28110e92c1e5a08421160d20ce417851d1065018e04680629fbb167c26e4fd396b614745a74fcf8a1a168a7e2c88f029a22aa122c24505193f062d789be9f4711ac3bd4f9f8b662752587c5ad161d082e293820a99c714a4671428782760a1a7cec459220d040e23681029f33117c7cf41cd8a420732622c45b18893e3e2d5911496df118c5b74c75873631d2734c1db1cd13dfe2359042926b3a5449a4f7b8112435a7b2c21b218d0f9606883e49eb70f8c85a40f181fe03c27a0c43517591f7e29d87de9ddb14bc8464ee380a64352766c223202130de29d8c369d97147480b4eaf8a5a3ff2752c51d1f453a3e29490189cf7149c7fe42078a4e401a01dc03b040d39be0688f7e971711845c54e6185760b141ee4e5580620af41c68308976f118416e841f176d394e2d286051f7e1ba42be8e0a9c9f3d6c2e54e4d8a76265270dc5b12145133e1a384ce9c333bb47664d6d88da3d220d2c18f034934c67df85c50b063952673cf471f3a1cca672c5250abd1cae10f872a97fb2ff42e34ce388ca3e62670c3210b76337e1dd83fa99bb02ac6134cdb891e1b9266cc27d0a4e181266bc41b20a5335613d906699a709ec30246bb8bfe1aea545c5271515334659780ed11d9333e5ac8b5f0a8a2d720eac27d00ba11a470d81d4999b))) (q (q (ReplayFast.packedGroup 6 0x69460981c5034538562d785d90b8609944528a5b0b5e17140ae87390daa1cdc33585d90c1e148413e8d05144e010c70a8fb1212138565ce817709be068c0c78a5c8c1f249c48f81450086364483a8c931242183c5ce4a5ba3461ec42909056941f0bc483f49138fa6170c0aa889b89da1f4a3ebc27b15b91f4e8d287d30fae16bc2e2873b0d4a21f44f0911d05291f5e44d85af0b8a1ce436a887d2156296a3e9d1a5234e1f5c2d785c50e761a94398868f22f21f4c70a8913205a283a3ebd1a5234e0a4c2e18265230e0d5c2234353833a375a149c5af0b86171439d86a50e721b543978e5f0e621bf4132846d046a40cc860915703060f64817821f20fe0b3c1a982ed223a1f5c656823f033a0a4a505c235141643028d3ca69234b16bc2e182650b8a1cc437e8eb502ee08d27cfc17715013bae7758ff29a0b118c8484cd78b86099466b4c27829a3d4a4d9c0ab08ce309c682492f8a42146c497493d8bb216bc49e89b3182614844218f9f1231276e2ec892f127a148460942d99246292c52382d913b545f62ca898ca11b09cc13c890a93b3248413a89d89c2b45f41408e1512d1415e84687e2a00316544c6831f20fd1f4e3df8ed30fa5335e0658cd69f9709ec13c884c9f3f0a0470a4eeb81fe3d4a086cdeb021a13542cf819290fb21f47bc8eeb14b52b8e2cc8ae28b2316847e544d98b2213625bfc5c316fd1b4613986d0976f107c5db46178b56185a7bfc5ad1f3d28ee2bd8a3a8d5b104c3564e759cea23a27afc5231d613b36236912a99fb015467e4ecb877a3dfa5c1c45f170503a602a80e88387169c0e14b8984e62e22609c45f1825368628d8f5e95c716747664a3b8bc22b8a1dcc0dd077127d62328eca921b368411a48d5a28a415c82e487d91361e8c0a688d490ab215413b890c90ab21f413a8854910f4004064486190c209f413a888693e709dc4264861922e09dc43047d784e61f5c7068a0f0fa641dc4f947d784e628443eb907713e9225651d88950836468e3ca827d0f61195e32b8898912b249413e889493cb09cc2f58a111e1e1f5a4efc89904ee277a496d1a3125a09d44f251a384f209cc48b4a3b84f209ec3c7841b10ad224651d889104fa248251dc27904f6214a4faca3b04e627d243dc87b13b209dc448489fa33e279413b889ea34309cc501519f84f609cc443487b84f609cc43d519d908a23ac4e88a6f171228728cbcad321212c0e14b8293232e2f4218dc31b21810f262d28491180e0f242c649b3949626cc581895922fa28028cdd12d231e08ca7dec1771f7a12d28ccc88d08ba28328cbc1431681295652a845708ba237272bce5704e11eee22e87baa31311745e3517b8b423dfc7e549af935e117c4e1504ba286270a7e5cf7120fd33765828d0511d523662ee857b0b0a176444389ff19ba1f5a401c463100522e645c88d908d22afa670cfc1178d334650f82751311220e1678fca90bb2174441827d1225217613a827710b92786668888304f62782444cce1111209d44314ce184ee09f448c4cd184e609dc44d4b11a0962c42417c82f08c61e8a577cb051406293c769895c93770bcc26848e9a25a31ec0c48cd083bf077c03a48db886a3382439c87311d2218c4508ed311111f264dd841b0f91231e46d88c708c62bba46dc45f08ce236a835c5ad0b5e26ea6f7c46d09a20be4174907302fa0d2c83549e3886a2eaa3eac7d517a237ba48ac9e304f209cc48a5179a31245e24dec5ab1379279e216883c910b45ec4f3889a90bf221442f82771229221613e8275110946564738d051601386670c885f04f2227270cc27b04fa24aa4d8c9c5083e26c2574cae91c31464e13e891c9dbf00640098edea3234304118918f85f20ba483f4faf948226b614089f693532b3c2328afa934f269c4d484651359269e230845f134926362d083fa91e7272420f89b4830f422c0c3893291e323cc13c827311e123ce4c6827511e521ae4d3886a939709f413a888c9207272c47f851d1205272e290852b1395237e7d788de95ef0894119486b90d6118443748d9917223624abc2dd148125564ab89550a422bda8b4c1470e6526f62d685af137945268b481e499a306047044b3d86060bc400d4aa188da347c89583d9077e38b254dd10d153222bc87f893e9273452449c85211535284e6688a1e926b24d415649a788d211744d349e784fa24a24e3c9c704e609e448c49c7925e09d44f3493d967a297c4e3896f22fa284a49dc93b1542148449e493b8a36149c49d518d8b0a0f328c5c46708be23728c4c27304f2244a8c3c28d223a37ba8bec1ad1a752046217842310212d4e22283da897312e48be497d92fa2d4a878ca3d0a5a24ba4bec51b0a4e25f2421c8430a421f0240bd0f115de10b440b4a618a7e29825a9cb530a4225fa8c2d16d010d460e20f840d156946062ee8a02a2ff034c60c87ac9ebb16fc7ae483191ae050c0a38830a2fb0f4c2d151699f0e079a564d16915922b7a8bdc27904f621728bcc92904ea27824f1c92b04ea278a855c46309153866417841f1021242629490aa8ccb199470c827704fa24228bbc0190026062a8bac98104ea286a8b9c3bb08090dce1b980869513064c54451718b4617cc1ec516f87b6040c1ee516d8c1224d28b5c27b220544ee0888acea09311b42ce83d89c3309ec33244d98b3a) (ReplayFast.packedGroup 6 0x176445986f72285195e13d82790f1d183e2038e64882f06c412085af0216069444a865706ba105c3074657821609040d881a5112a16bc2e387310dfa176432b852122861bdc3cc81771d6a20f23ccc10b080e39c42d085c320a11bde2e38f090e62169437b879f20fa1e6232bc5d90f1e1efc28e87bb2285069608584070b860692307c7f710410a4e0d882410f6241143f241b18216090420d842f085a06c414980d50bb2101c50283d71fca27b417b91051ada11548a1827b04f2216a0d8c5c30216101c0d285af0526171c398842d085e106c12085a50c1e06c449c8a9a836317643b688b30362221445a904a836316bc2e387310bb2301c1678f4908aa06c48a1827b10b5183e2ec810b12be2c4446681b108ba2c32149c10b085a10bc20d82410b5e101c2d285c70e62289c528876d1cca28d432b9103113109062e1907b0526183c120879d0f5a1e8428e883c8f4316bc2e387310bb2451c40d479d8c1e1faa3acc7dd083e1f8a36fc2cf1c1a20f220bc5d90b8614745e3845d0fe6105c40e42938b860a4c0c2810d05e20c0c83f90508527183c12085af0bb2042c20387eb0dbe0eec149875904f61e748a1851d1ee620ca3cec4551f7620ba3acc7a108521e5a149c5af0b8e1cc42ec85a50eda0a4c3d6827b178e1bde88188028dbf1764588851d0dbe09ec5e3846308ba20a236fc7a108261e72307c10b0c1e109c2168af28c1f042c216842f083609042d784070b4a183c06a85c70e621bdc0c28b9d0dbe29e48b588aa8def2a642d785d90dee1d643b68f832286115445a8fb91e911d662e387310b4a2334881854f15691bde13d88808c1f042c216842f083609042d78a510c1e289a36fc18505ee0432307c76d1f6228d428f85d913be2f1a2b0c801082e1fb21aec79d082e1e5a149c51d0a3e2012120c293048216bc2e387310e1a170c0858407034a176483d8ae90a3a12446038e21059e05dc46a86df05ba203c230914304e61f3a149c2410216035421385c3080e069450142418fd6170c0858407034a084e2138a4e834b11b48b240d58b5e171c3978e5f04e60884140824101aa43d2085c10b13a2042c42281a50426042c8cf919c834b042c10981a50b5e171439d86a505261ccc542814d05022842149c917184e25b20d2c5c320f6042c0d28293169614a41ae8ad4852706942b0810b04260a4c1aec06f06ba2e0c59f435d82162c12149c5af05260d74599916118250d762d785c50e721b543988ce3109e2afa149caed029a3d4c4ff41a58b86042c10981a505260d742948ad48ac3042c10985af0b8a1ce436a89e486bb16bc2e287310dfa170c132813f05250c6e44d8a0a8427042c53741a5a2f640ca09fc31b0469042e08587cb0c1e172c39d86a5027e06941028a85229e2d020d2c10b034a04fc3078fcb109a446456e413f834a042c2e182650c1e172c39b873b0cd61a94109821d027e1bdc1028733150a377c1ae856109590d761ae8ca901b2353a37bc905121a083c86380131202138c47a804d008632a209fc2130b961cec3528a0b027e2a141a8911c827f08742e5873b0d4a1cdc30987310dfa170c3ac890511fe23e41078e0d187243f48638ddf09f60d1c478813f1bb5084e2e186f70a42240c28f821311ed1bde2ec85c30dee226c478909102aa0e9c4d346f78bb2282c483827906a226bc848460f8216267a1a8c521186106962e1907b0349084e1d38154834b042c2e182650b961cc437e823502ee3ad44e6410b8bb2170c13285a50b5e171439d8f090d4a0694109860f06a208743f586f70a361eb413d8cd3041e042c14b46f78b5e171439d86a50f521f0442182050e66042c5ff460f842616bc2e2873b0d4a1bdc3078351041e199458147d3a0fe08ba307c6f70a36084c3e985af0b8a1cc434783510c1e199445289b315dd183e2e182650c1d042e0858d4e8c1f146c2d785c50e721b5439b86c10e6217642d2815d203621cc428860f21fe298a428ce7b10a121ce43984e314ba43fc495487389c6227237bc213034a16bc2e2873b0d4a1cc434783510dee21cc0a18b890e66246237bc213034a0d4437b85d9114224bc6828a5e8427244c44782130fd5244e10981a5109115860218f9f034d0d4681687d28427244c3e981a50b5e171439d86a50e6e184c36085c304ca2494816821d127a146c107901b0ac2377c223834709c60cbc1a88cd71bb61e146ec813f842604fc14b493d834a271c49e492592261f4c0d285af0b8a1cdc36085c304ca40b410e89db203624944868e3114da16ec27190578646111c1fd4cd784ca245427184471fea010c65a862d150124962e182650882335c6ef82091249276e52589c713b540b62e1907a9c2b1654223898c9aab430c52dc1ed2289244e3e985c304ca226e86082f11219224e77789f6911f146c807484f829a316a0e2c62d046906960d285c30fa641ec0e285af0b8a1cc42d287390daa1764427888f0a4243fc41c488f8f7a051c855484f84f616bc2e2873b0d4a050c56e87332231071648981a50b861f4c83d85af0b8a1cec35288dd038a1e3c8678732838b05342d785c50e761a947a98733109d06962e187d31226226c83d85af0b8a1cdc33585d90b8609940ae8e15088e364426f81a514b6051452280ab1aa906962d785d9113221444478795112622742908043031e)) (q (ReplayFast.packedGroup 6 0x8d408582312082166c772477b88da04841768bdb1de2062c839415f82be1dea401c46d08de0c123bdc3d50bfe00ec40181550ef63b3444183d88ef700ec0aa83d50bfe29fc18286230ef5200e1ea803b08da11bc0aa830487ab0f5401d844504c6430421f43d590060f5401d90c120b22e1a401c3d50076098c6ee8a7f170d1c56275815487ab2f0401dc03b0e2a098c1ea844510050f5638a8263007621cc40486f307a9220e2cc83bd006621be7d183089013060425e886e87ab1c5440485ff04c6097c01d888707aa220c76384450c45220e01d871504c620244398887006613dc2ff8bf522ee41040a4849f1f46163c44143d588d60f5486980c916ce056444ac0f322fd221e38a826309ee1c5440482630076111474483db0b26167444185ff0a05220e2b38f2909b921ce57b8873007637ac59e871504c613dc4048873046616542cf8882910b154c7ed4883867a17fc2b384dd0a070564281480980761c544418263101213ea439cc4710e60f6c01d4883807621cc440cd45075121ce38a8263088921be0c48e0916a51c560e2871490db14bc2a98b62908707d40fe90ac8e9707bc0fd82a88e2b08d41d8803b0bfe1c5422286f30c463e8c3a58843006641041789088908700ec38a8445108520160ac82ae8e2b0ec42ba87148de72014379474b8e9608d2153c159054d1d2e436818509ea1d2c436c15917dd1d2e3a5818510da13ec2fe90bc90db111438ac1590e2920167ec88049087385c1ed474b84360ec22b4c2490e121d2a01dc1590762159c01d83b10ad2098c2ff8c03055a07dc417cd1b215a13da2b4c5ff0a5e0abc2b4823103da167c28847fb87123bb23cccf350f311ece6428c97021231da3ccc1af0a211c5613185fd055d00ee02781590075140e0f781fb055907060e08c89193606746d241c19b6642646cf403b8a0600ec57b83b10bfe15d4156886d18c2098c2218a7f0ada1c540dc909316ce070411980d3143230643c7450390da0ec42ff8575055a3184131844314fe188c38a803b15ee06e43cc8f290a06004c50c87b301a630640e0878e8f3321b413184f7076217fc2ba82ad03f6159c3cc85951fb91e6601d82328e2b05641d88c37007718b401d4503864a0cac26f8ede86ef0ddc0ce8d2e86ef352c0678d6282bf17fc13185d480770564436826314fe110c1d885ff18060ab463081fb01a61fec0fb815f002600cc0c484f70982188c3a1803b08aa1e6201dc6230ace1d0c1928377105e210c64b8cab191e329c6648cc7025600ea0afc3b110da098c2218a7f180617fc15681fb18c2034c3fd867d0c460a3c3a187b308aa1e640af84df065620bc4218c971956330c6478c77190a2fa4013812b0212025c746415f876221b4131844314fe188c3d987430ace08b460185ff055a07ec3fd867d03ee062c76f815f064a0ddc4178843192e32ac63b8ca70a061c5464247fb8bfe0ab431181830ff314ec0fb81e70f673bcc0394799a21a1fe43cb87b30ff609f43cc486d876217fc631438987120eaa421c19d165119f625e8842885f19f40ce842e8cfb373433e8de086ef0e241bb482f905e3282429cddb1bb20ccc654485190c2465a427cfc91f7d210e81f830a906f2154302483396520674417cdc90666372a414ce5d110d209685d82bd03020c2a083c5a9020d207654a90431531203e00f801d0141140e6538cc90a06331a404c2f1060612f4839410b85da042a402c805085610444124805906e106458a48038c5a0144400c2330b420f6a3fbc3910eed1fb63f68b42839b05ec0e647f3968a051447747ed90122cba04ec0ed01391f9615782ab83e20aaa375c6eb19c91f8e2478f808fc32e148378e3a88371f1420d89608fbb106c41e47cf8f9e11a422d88588f9f214c22e89428f932f9424f90868eb328d416e8a448427084c3ac47bf936a119c43a41c38b8e1cc478486fd03851ef651d8bc68f773bfc7db47b98bba450a3d8c41f18b51e862928ce520ea429c2b190cd025e3a4a3cfc8831e151e7605e8c9c8e5716942e287310922176439590348d170eec34547998a42424237bc2d722651b7e0aa86008caf167c1138225097e0bbc180801a8c1f0a0478845619a3e44c4181907289ab2ab42098aa8885f32cc65c85031945105e232894486bb06145df822f05d60bec83f429382fa41ca120c5d909223a120d8c2ef20fd069629e8eb2825b36bc26a410b8b2208c206ac0d5108a042c2168b3f01ab03543e580d50216109c4da810b085a10bc06a8407025a06945d689a0834b10b420d89b8825b0694085842d085e106c06a8407133e09044e1886f036209ec22a812d059e2eaa120c41b10da090422e89b6848309ec3e4851d0bb233820d2c10b084e069406a89b4836326e481e89a081ab03540d8824102160a4c2d785c70e621a3c2e187c31da64282149c7eb01ab0a4c08581b1084e10b406a89fa8527042c2138a4f036309042ec810b080e06c414984170c1e195c1ae83d70ac23eb48a145618a42147c3da435d8b5e171c3988657080e169436f835d2206158417e8d448dbf195c2ec84070dbe14848a1845517511b7e3dc84130f79183e20b81b1048216bc2ec87b10f2a468c29091890fc1105e149810b080e2a82149c1b1048216bc08584070526171c39886fd082e0eec30786f70dbe1a2a37bc6570b5e) (ReplayFast.packedGroup 6 0x1a6a42bc95f0491213638e8856906f2cd4470814714cd1c1e42182490e0e0d540e048079cbe386a3cccbf50f311ebe1048bfc834b252c458873d0b4a26f42e287310e6e3c2477f86c111b220dc7df81a510be21842a28493098a063c86382090f5e23ec61d884c8f83063c05d8d2c8f6b201c3e085250f69201e2968527100d216e4888bcf10b520ee0c081891d7a382417b82fe9043222c451827713d11e8e3d1883b158e208252fc23308de089c443806b21350c0629e859f20fe0c0425f4a4995b611a44774a458b3a128c18483dc814333e469c80a09433111c83480d29423032439e8a10911709ec139888a942311040694a0f8a22144c25183709417125c298890d057a32da502c5550a212196891886493ff15f445d42d985b229224f6c925041625724f2c44f1f8e0edc56f49b18b5616bc4d849df8b4a109c1db8ec2928b27ac13b88a491ff14a4295894490cb2b3c296897a8ad323fc49888ff10c905d624b81750ad1276e4f58221133d2766405881b176e20e24e1c5c70e622f1c7d28523131126e62328fa0936f463c1ed49b38bee44aa4c6c5bb086a0c844c688029047208c6048b108c2b2d04888910f0c2a389a4d7cb4108ba29648cc828113812686591884b017627524bbc46f0e3525b606c8d56927b251c06480d2922f24f448b4955903a25524b1c40712c61bca4aacd591b2a35e41238cc0912b25b44aa889492db37dc65d83351bf1257e1818a0e92ab0cdc1988cbc929b15ec69841b1860206c2431c5230a56218a4a3c28d1111250e03a909a91ab324c46a8d8c927b09d413c89e89237408c5a14917923609cc49848f791ee245c5a64809894631c44044935942a298c14089c8925f42344ec492596123d5c582486584f6219248cc5db1381245e291852915ad244e8a189cc920b22344fb805d123921fe2998c5d10fd240e7e086831f7d1c2612485310e1232da480c52b224d23fe13e8279114523e62ee8a1e91ef14942918acc8e37177c38d48d58666363a443d07f18e2221a45dc5a71ef922265e88888913320c43f34895997e0ccc6fd4889a0ca37f2443c59f101241fa427cb39083e2bf2423cf0d164d20ce5918b0b16ea23ba404c36f10fd20162a28b468ff740c442547f9960e211a3bdd0a7159d1c562ee8a168d771aec29385250a46251a35dc6bb12ee14b456546bb8a5214ac4a646b98e6e196c82a85568c6f219c4c4897b185a247227fc5950b423c120afc59506ae0d0c4c6412b8c5a08ca01dc04f218a057c755812b02be00ec1d885ff1d8e086c5f786bb023a07dc626442f846a060c84443399a0e0ea201dc12b06721c5419c812b007617f477c83a8807704ac0af8339121a00ec718889b09f216ec82b4339876204ac19c83ffa04e0eaa19cc15f02561c6401d82310b421654505844707fd0aae0758d6a8257057c11e812b02be0aaa157c14511a50aae2fe82aa8257431409583b10bfe300c3bd815f055e0ce45e682a9171a07fc1938f2f03f607dc09e845509fe41a42178b5d20aa1ce436a848b167d155e838863711150ce601d812b076217fc0af8c0305520abc09e877b171a115418884ff0646137c0fd823504623dbc2cf907f0aae07dc0c187fb17e241a4341842f16ba21847e4884f0b8a255439b87390d721b5419c8c5b05b62cca217c42f18d51f9625e84f68ef713fc0af803b1c2a08c227fc12b08d62e3401d8c9109f50aae0ac87e4834b22ec4448fbe82570ea40ac812b0bfe057c155412b8bfe057c4024129825204ac11c8e7906c5057e1d5815f09fe098c01d81a5088e1dec6488f028ef7166463d82ed1ee2165c2c7826302aa1dec14d8c80834b3994834862282bf0eac27f846f171a098c01d87f91df20a8c0af81a5045a06240c0889909f11fe613183ab09fe11bc5c684fa8adf03ec7f44503877631ea27fc263007613fc14c85030b32177c2c7808706ea3f841c38ee08a0713fc131803b0ade08b42818189030222642ba84f88f6709f402e90628adf13fc131803b0a0608cc2b087b3088e15bc40447b384c6140c2b0844709fe08cc2ca803b181e26322b7c595131a137c71c856f2125140e27f826321f113fe1d5850304c600ec27f8189030a12f43d985990bbe163c3fc829b010e392477083fa8ff301c444347b382b213fc1d582630076140c11681890302226412f8c9120d212f40c284f90bfe0ab47a18ee11de607dc3d98895002e0c9c07b8c19106622ba27fc26304be00ec27b84fb0b7617fc3fc85990bbe03dc11c88d50536021c7248449002e13fa46ac47b055a0d9409488cd83fe2df23fcc15904c613ec2ff82ad07563e8c83484470a063bcc44a800f0ff22fd244ace7f112922ae2ef849d1105228619b8c729133125444148878bde24d2439c7cb031e21023d9ccab18ee1ecc65381bf10cd040e0818baa820318e4639833319f2028443981011a6d220e68583c1003502c604b80b090e735041998d429007177c24e8fb28a07098c1d58503173a111c8348623101217fc4014809834a0bbc1809072900714f42fc8c2f071e12fa281c2630a0617fc27d450384c60eac119917b088e41a42814717802e0c2a2b0cc8b0ac1140e28181c08077013c01d43d584c637d20afcf1d17b61c5a085c803060a1d04766915b07b100ee1d8815f088a13ac1ea803b02be111421f880304c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bbc2d789c88d733e9c04d88650b4a25ec57485cb1e12285c2ee8f608cb325cc4a88bb712b9192616e82d7150d190e16e84b4807f00ec8cd803e8c6f16942ab86628c2b09d44bd45b3a2522404890440188ca108c16a840083b307644a8458d8a4e1494490458599ca0e042a190a88aaf176c4b344018b4a100439885c50af62ef2200ceff0801131e0ca825c86070eec7ae830305e21f82156c46d001e426a0ecc52d0a4a262208fc11f03b20ab21f6c7370c261cc436283ec8837063c580440fa21e12b418a911e8803463433143ed9c063394189c35f06250f4620f904686ab16fc2d18401049a021a189c54317350bae5018a4f1602185c4da409b81360bac08642b991620bd4213880b0f5a1f6415c884885eb22c45018ab311962c2415cc5dd04ee289204dcf1901360ae412480d505b3138c01d420784ea280a04dc09b0b86332c2e182eb04922b4c04d8e7505ea42fc189894b040e0b62189cc2f0f5d0b6616c8ad30626119456c85cb12a21cdc3098a4115a2441c56a43139296172c39b8613212224b448a90eb138d0bd61758249013639d42e18c2f0f5e0bd41758249013639d47d3894b15a64244180ccd11fbe45d4180827505f2151450e4301a2ea261417dc9f5120d0bae78c82b8840f061c40f8fa7040d0b662e587370c261cc438682d913da2c2215cc2b900760bec175907285eb3f7c47987b7102e207c17c89f5101a249215cc5c301aa099450542078b562f1a04dcf190135069610485628137170c01f8b9d013600ec27184ed05ea3f7c12485c70e622b4c2d281151306198c8ca8cdd0f7e27d4463416388463c2a04dc5c3007e2e7406a824905ea026c4cf8875120e26d44d184230b961cec3528733028e272204dc5c3007e2e7406a824905ea0b3c10388090602125c2ef84fd0b5e171c39887370e5e1cec77f86c11cbe1a940b181a50136108c49f8a2f229a2a120d2cb410349026e5ce816307c2119c1e683d10766161c2c5809b0156168c2dd87af0aba0ae411f818f14da2a144c042b9a23e12b40c786e5098e256c18982258e5a190a0b1d11102c5081e7e085c70e621cec3478eff0d4a170c30a87f102c606942338206834b219c54288a482c725745428a4e81c321d44da87cb1aa2109c2be8eee807f00fc08a886501c23eb40744115822a464c44640e981d217745e3857d0b5e22ec0bd890681d3265c48e85af02f61ef2070c86500ef217445a8a170f72273201fc03f00ee00ec07085dd022a22c42718fdf01d22f1a08ac27504ee219a074c5191fa2125c276823512b214dc38384270f6903864588a03132e22344fb891d0b5e09f429687d9084e02ac2c2407781aa210c2988249092e099403b80510a6e326203bc24909da0d5410e8c98807f00fc03b8f41007501de06a8857046501062978884807f06941198227007e032403b87ce807f06944778adb131601745248a211ffe155c119821f0ac22c8c58583b50b5227542d9878b11de212c4d08833015630ec20786cd0dae397c36c858d0c92196412183ed0572038408a8163074200fc02080e8840f0f448518a0714a63bac4df41a5846606945408207044a3f0420d85dd1e021c2450b441b8076106c78088b11f82139c31b441b8076139c35d4225844a065c11380c91f821ae42ee8f0108361c264498a028d73219420d88b11f8216947808bc70d72215442f86b31dde3d1c4a8441b95f62d1c41e8b1b11c61f044e642078e1208cc0d28a8100761a0c2d0918f0b2a3f0489883db0bee17d422a840710ca1f54434885d109a081c55f841a909b171439786d90e62213442d47d588aa2f1a384c233034a2a0401d85a1231e087c7e0913107b611542038865120621a442e885f0b8a3e440c7872f02f6397c7ca8242834b08cc11382250e1200ec2718daf09da09240d2859f044e089401d8daf097e17dc8794709844e0324112859f051a0354132824910ae1c246d7802d088629fc3ea45858b8a3efc3988eff0bba16141e78a028c6f18dc5e347cf91de2b6c4c589a1158e1f3a31bc6370b89081e3ec8a1f123a081c50a47cf80ba33a220dc8b31f821f3c2f5885d10c23e5c20d891d179e219a3e7cfc10d0621945e3845510d61f3c45a8b21208a22e231bc7310bd6272c31b4acb9f821a0c5e34ac796a205ec4c54abf910a392c7764aad8bbe44da25cc46d046612e44eecbf51287426c0178942930f0afc0b44611840a18423d7c53d0f5d0c3615f830c9263261c538898712611ebe7aa84f8839f08240e742f98a4e1eba0b4c16913b90ba626882f905d20a4c00d494188c2117c4a0483b88da20ec554909b00ea05cc55641df805e077a55ac42d213d2ab6017912c95532fd46f5495995522ac429689589553149c29289409137107c757483b807639d42368aa1086a20ea25cce7511362a84474822d09711a6e139869a936326c484849f38442277a395c3b70e5526c64d88bc68fa3109c3e8430d861a08ca434c86904ea27ca498c20912612a6e0a287390daa41d253cc59f200d242e13e827712150706847822d038121660bd88ba909b16bc5e788350f1e213442c485b906a216a4fad0dd1f26406a204c3b5081227d2032c20f00c9201e0cb8f4321c11bee75888070df527a658c8af8937b06a469d4911a03a092247dc28119a905ae16e816a91b3064c844488b828e) (ReplayFast.packedGroup 6 0x397c106842904ee0ae614a81471c36223213bc7390daa3b245a0420d926a386c50a411394aa1cec35287390daa1cc432989c913821d9c43a89970852051c88480ed1fd60a5c089847308ea08347b3426b81aa170c536899f14b2336c0b1854305d63cbc2c8826511b103a60bc83a7013a035415c8d1b04ee19940d480e914aa171c398868f05ea09ac48e852b02f6308217ac9191f4a241a13bc09d0cca027444b8a59126603a42ed8276857302743328fdf0b8e1cc437e82f50e761a943978e5f05720fc41e7898087e329543418fa51ade247215ccfdf0b8e1cc437e82b905eb3f7c04e893305ea3d1c70c43cf91ce45a459d42f58a5605ec7a38a3b145222746338a5c8573241c7ef85c70e761a9439886fd1e8e1ccc4388147138904568878a07182a233a04ec179007602742bf85af1f8221d43b687bf136a23cc2e587311dfe0f3c05587ca813b05e42e387310dfa02746038eb5059e05dc201809d0a3a176426285eb092214742ec85c70e62169c15c8479111a232c3d689f311a502760bc809d0076045423589ba822b171c398803b02f20454475904f074e2d6c6168a1c822b05e404e81150bd217ac2e387310a9a179401d85a705ea169c2e387310e5a0fc423cc507141a280c2e487d887e31cbc36c87370c2605e443a888d11961eb4469822113be1c7424788cf11ce438c2dd83211e5e2b0428b907f115504562e3873107e2045434184c4822b3bfc2918b09102e23b45978f9d10910276074809d092214740bc8c071c420b3c0bb8115080711ac89841158a3a176408a84c481d315f42bd85af120e272443a88690a56118c42c409d813a045423c85c70e62295419d8636813b03a401d81790eda209c23585ff1f461b1c52a840311d6027442840e9822a03a22a6c3a7007503a61f88479098a178c07444c5978e462c465915d15e511e62f085e713850fc601d83a702f10cee0bd86b8857326d43e589c1084e1caa13bc52b178d027628e852b013a25920bcc17904ee2b144d588bf1482051c13d89ad21e909de13b8179067622fa13bc6ad02ee09dc291851d00760a3c15c81bb0d5a05dc0bc89ab016e16bc27385c715a21cdc0c7848f0cd61b0426281a103463e3c04883a30a9a0fc410a42b98d5a05dc0bc82b9112211e215cc17905721ed436b86ad02ee12a435d8276857305e43568177057211e6891827685731ab40bb85e91f221b920bcc17905720fae1f5894488ef29b413d88e685731ab40bb852904ef3eb435c417980761ab40bb86cd04ee05e4386857d0922171c422847911d505e64e48179167d09de15c85290d5a05dc7d686b91f2211dc13b867a8e1b14a47918ed70b5e10b43e5467b942a265c3ec90dd08f310b454d447789fa237447688750eaa239c3ab87ad21ba16bc4c6842d1786394439b88cf042211dc23c86131e0e339433d90ca857314a435681770f5e15f42e387310dfa12d416e82b88d9b1ab40bb870d0d9a1ed6273803a8d9b14a47c88fdf0d9a2d523d7c5291e463b5c2d788f28e1b00ec363845509ce14a435681771f221ae4473827714351c2659d8bb716011c1e35681771f5a045435c416385b6058a372c94904fa22da36bc90b117d0f0600b83c08d9b124479146ad8b8600fc54045118dae08ca264c4690d710fae13d827311190e0e0fa90ec838716940e1857d0af630ca157c429055d0b8655e852d12d10abe29482ae85a703b472b42af9ca60b5c4a64203882a080a149c01105250a862989052821b0614086429f8b7a1322101c46307d507561478830833317746374191883e3b420bcc4911f69047e10481d481c32cfc5db8b04816f14a42918ad8807f00ec070919b055e276485f803f1f4e1b3405b89ab156627dc2ee85af0442047c56a849113be2aea08fc0e1217e08cc2cf803f046a00ec8cd82af13b2026c7d386cd016e26ac5628e2b0e621a3456c9017156616bc29a817904060a6414f82a117fa150c55d85110a1e3dac08f41798a6a06440fc81e4816f466c2948f630eea2bcc58489b5140638ac21685af04421cdc3978f3d1ca2184c72f8203042233942a183a503222c14603903705a60b840bc8199016d0abe2e186cd007603848cd8fa7217e00fc04d89cd159e2d3c59b883d15d2405c86e87310e721b1436a9075027a00ec8cd90bf0466167c1138fe300b63a0403483850706284483982cf2015038601d90bf013616947d686cd01c21c242e38731055e2b6445f89f7202e141a157c09b01c242fc01d87090b8e1ce436a870d1f5a14a42d290bf00761c242e387310e5a1c1c39c86d5046616843728407086a2b2c77d90750d5a0aba396c8dd0a0e2852386cfad11c62cdc627883c81c31b3485f809b01c242fc04d89cd11c62cdc57d90dd0e721b543d8814510791b36366803e8e133f7c46d8fc08e0f1eb474a87d885eb2cbc47690b5143d038607082b985ea16bc4da40e1916203844d58ad9101622fc4fb85af202e109c5e740e1916214a407082dd1c9e16bc15c46e5936e08ca0c8c535032201a437281af2172143a372c01720e51b3637286cd04651b960ac8c368daf167c28746cd8fbe17fc29d859b20c230da35cca3b13fe2f1a103c46505ba41e4777403fa17e170c01f809b10ca3e9c35c865913b205ec51d86cd15e610b410390908d9b28ec21386cd212209d44fb46cd976e)) (q (ReplayFast.packedGroup 6 0x434c49e419b880620040b6803b08ea117c0cd8747077e15d4064828d08322f448328dab1982067c6f2419ba1a61d040648197051a10645e890650335106614684d10832443a201c04f08ea10fc82c8af70466065c2ba81c082db00ec11984ad051a05b4027881d0335091e1238402833736ac660819b1b8d134669980dd01a23232262c15d12a912e623684d08937003c38b447985960dc223ac4f508bf00ec132841789d60ec218ac32b051a22545a08bd1223e44448878315015610946ad440b81a6102c69588a90286435a209cfc5028a050c51344038f8e1fd43ed87cd11161e5a1d0cdb9074236fa1fec1f703e2079a1f8c46f17190f660a38c5a87a3028460c83310c710f3e00d80f701510f2629f849b02fe12fa115c58d21e102a611580a8878306a470e43838a4e308c801436f83fe13721a8c5a712110cfe67186f120ed0bd6813830485a70edc4dc416b8b4e11940b542b981863e62156c74706120f6a152cadb05ba2c2a14bc941082e254a141c649204905c60b8910084ef460c26a40419dda18bc020420d8a5e2812054c3c30151081e2ef90d480d301a415641798a76291459085651582143c89c8ebc822b045404e80e101aa11bc33a411581c2035429985df013a170c8b14113a0ba0dbc21740e181c217fc01d809d0b86044c203817908da466c08a83d922b220ec2cc81e282f30bac089c0e10bfe00ec04e811308da466c590903d1f821714398872f0dfa1b641a841158bfe14e41798eda8227038401d854d007e05dc2738fdf0b8a1cc437e85a713b205e408a8bd70a522acc55d87bb04190386089803f04ee060c0be817700760274070846d1c123af481e82cf1f8230242e387310dfa0a5c7de40e185d6044c01f8177016e3b5c2be85890b961cbc72f827701c21cc437e89d902f243247c882831d6a1ce436a87370c263bfc0c1817d00760a941038ad102be22aa152cfa715e62acc584877515ce339483a90cd214e11d42a8814b18950386089803f02ee172c39886fd1d6a038214bc52915b10a0e08985cb0e621cbc36c8eff13b205e41418207158a2adc38e8aba85072bcc572871d15cd09de254809d022600fc0bb8277080e0bac2368ba71bba3f04167882284ef09dc2ef811309521aec01f809d0076172c39886fd0506464419f822d09710a0e08984a90d76172c3988eff0cb20a0c1038ffd15b10a0e5598eaf161109de2e18113007e05dc04e8277107612a435d80e118b223ca13bc09d0b86044c25486bb007e05dc76b849110760382089c03b013a170c13b82f502260a0c39e82d28227170c04e827702261cc437e803b05ea0ae420388170e7a148c5ed83830bde0a8c15290c302ee060c14b908920020f0215cc03b05a62f6c1c182a3054a1c64861818321120b9c82e835705710e0e037854108de341c7148bd31d32021c1ab8fe085a700ec17a82d2850700ec1c1846f0e360a0c217438386de0b9c251900885eb11bc4dd42eb87a22a32169c54108de00ec220835b0c4617e45ed89910546379c0fa908e85070a8c5ed427789520274237803b02261cc4397868d0db20b4c299871b04ee46443b6919b05463f0481581210f32039c2a1828305f2246a141c9610f8a25cc483871d12cd09de2e182eb0f86044c398828304ed0bae17a81130e620e0c5848b4305d6287a1c1c52b1ff90bd616981130e6e184c04e898912e62574291853309522e0c0358a5f21c61e62169c1130e5e1cc404e803b05ea101c16982f31bb90b4e2e187c311e609dc2d78221106a2b4c16983c9209d0bd604e81130e5e1b6439886fd00760bd43b6919b06a305dc75a8b1f108a274459f871d16590bd6089873105a60bd41c18351120d0e0e37e90e5106a28721a8c5af05a62b4c3e2891d130a088424889df12cd0bd622f904f06a225ca175c45f10690b4e37e895d21ca2c1215cce4907f90a5e5eb8eb5109d044e2e585c70b5e044a141d029106909de55a87d113f509ae39c86d50e6e184c39886c50e021e82106c20d0fb103860708ad4841b27dc7b18a0282f326ac7b189b4822b1c245684113939223cc214841313461db44df40e98a56216204ec09d07d603a42d38683022605e42d785c70e621cec34786a5041a148c08a8662841b287c5098ff282f302741f58683022603a42d389d310ea2704291820f08ba2f22089c0e9013a267c2d7811282c70e0c7bb4115935e3c42089ca73114a2964291918881d305e404e80d506f612a407481bb041a154c7768d1b1e5e0d7c0d483a716fe0fac13582770852172c39881130d1e3bfc3468d3b141a058c7028a03022a1644401427787d624d44e490cf21e909ae1f588a514b2298c4f589db05a63842106c09d07d63f7c2e38731013a05e4074826b04ee0a0c39d86a50e5e397c04e820d052e447c72d88e6852f1cec352872f1cbe0ae439c86d50e621a3c04e817916820a040a38a0d162604543b687b1222108361068b3a85071cec35287310d1a3bfc32981bb139227043b38875028e0a5414b8b13137e1db44cb911111e603b414186f916d23c2c5b7847316c109de0bc809d0b4e29b44528a5914c6123c4cf868d1fbe27ac852872114a60edc3b682ea84d702740bc80e914aa3f7c2e3873b0d4a1cdc36087311dfe06ec1bd84a916fe09ac0898277223e239c72d8b3a84ef027439d86a50e5e) (ReplayFast.packedGroup 6 0xac46bd83cb06621412042c0851af605446df408586be02143018dbe810b181c1c48db91b7a0d6c0168d6106620212016cdbd1a8e0014025800f005a031c6db8bab222502166dc82b31a8e0f2c09e8023000a306c60e809707ce0f940878e91010a02c2087c3cb00461ac435a866f1d1619c41718735086211841bf810f090d0f961f28e471eb505461af86031a8e008c6de8005011604bc08484810cba05441bd8e350cbe36dc75d8f5b1b720d141d54603993a022421945eb86860e2c1d545e79e8a0e2c68685e3811227e464e448986820d14219cdbb1b7a351c64e801f000a10cc1d5832f008a1864357834d1b7a36dc7ad84891b7110ce6a3801f000a0dec1c583871a1a36dc19b8045017e186407e81050c7635d41f28432815b02b46ba45e19a8e00141f083f521f635820b9c38d057a10bc0b94591870e100a2a7c0531a8e001404b813908950ee66a38d75020a32740448db70772100c6de44d39e3a2a42219ca911ac1100e1ab83aa871338d46db43499eb63fec39a4317817a343210ac3490e9d071e1a184d28043008489e41bf9ce6327205fcf7b01122342004c6af0c760c5c00480be826b0dec1d54119800a1ff2068c6dd0865027e2ba8c9880d70cd41f3801d8c963dea002c06b193a17841ab85911af617241ab83b106ae03f40028d0d00d6327400e80890b2235ec2ae85751b62027c02f86270d020854147815a813f06ec0df81c71b5a100c6ce406b93f2351c6de8e731b6e16446bd83cb02b23774035846f023235d404f8dbb06b60e2204fc0051a1a0df4555844d1b7d01ae2c88d7b1b7a03446b08159000a049404f909a800b16446bd8c1f0bc6045c08e8d470bce0dec035838b072e0e4c6dd8db7056a001464e80bd1c820cbc1a28dbd0a9e36e41cd90b10d523f5c3578bd51e560c5a002c5e7071636ec1cb837b0b2235ec2f181171aea351c04c811d01fa307c0ad8135132236fc6d8839d089a024400245e78b2235ec2f1811d183e179c2f4c7430751179e6a38e81193a03741ab8dbc8bc716440ac8d7a8bc336f406e8d46826b04d46df45c9807605722cfc8170ff116462c88c9d1a8e036c2c9c9f91b790fce1a383f307de457a2c8c0d91a8d15362d385230cc114fe2758cca874708240bd8dfe850b08240e641db89d200ea0ebd0151e2104de25781771aa9018e09b8898804b17cc2ef858d06f606ec2c881f50a7e075c25e81db03ee07e452b835f1c923a1c3188eb90c06436423d82850c560e8c0128b9f00c514fe2cd85970b1e166429f854d1ce60e4c0f583870c1116462cb8f510b1a14fc0c281e907262f82094c12906c91636037818514b629822bdc4ed00750ae61dd82b91d8115be43b803a8a9b12fc2f885a28a2f12f4182450f828a42aa26ac03b0519134601d80d4898f149c80144c5830a026a25cc26101f111d6334867888bf16842c984c68833203c022437985d61fea18ec03b04c9075601e805907363afa09bc8d703aa051452e40df81b6037c6414041808205e42de813685db00cc0188f12859b11b47318ddd077e15ba09bc137008205e423684a90b86431454089dd0b8601040bc90c5150205dc1118e5d026e12a40be84b9032638241678e63080e0bb42d1848d05990bb623685971692139c04383091d3a39841b7417981c2035209bc1370b3a12342cb859f1ee241242038f17059e05e410b8177059b387c2e5417989521cfc1194137808213042e18137074e05e418e82cd1ee2421c08a42cd85da0b341918318863b04dc2e184c1008205e41bc8d5d022905e61d38f7100960dec07e85670aea18ac23d817906be44bc75b83791dce18c418c8603050a0ac41d183e1004a2d9418e4179810e45b41c98c7a826f0ef41dd85a10b3214e402083a70c360de409b8e09022a159c114404182f2139c020849d0b7a177c37740418b7a0eec020417981c212a42e1811509ce0994236831b046a060c0bc440b908e2c6a201c40307550b8647f82e08807100c237815517ea39a484d44038bf6059c2ef852f1c4a0eaa1ffc53b0436079c7b2851307163e1a1edc4970a7a32da1e8c2f711d10ca60d48a8a862b14f47aa42ab851a021a123c28d05550586869874102c1034e0698d2b048e39bc06d8c86848f34ac63c8c7c848b06d40f440f98076099407c819b89ca0ec2095c03b04ca174c095822d0076099407c85d1033613842da824500660afc3fb8308848b1394440419b80760574095862d0336032c205419ba0b200ec0ae9065219e366a095c04f007608cc11380c904ca174407c84e5048a04ac4d98777075104ae01d815d20b2102c44440f9807603e42cd812b051a021c1af8201081e18c207cc475007609941ff80f882db365c6cc8333192d03e601d82650ba605b4116862d0076099423a845f01f2066c5c990d30e8217345f3419b893603240ae90590816251a07cc16d0c5a00ec132847503362e4c1ed8e89077e0ca40ae80f9048e3e1c1e8828d16822252123c4ad051a13120cdc16d0c5a00ec82c831502ba12b443c828d1b2632fc6ab80d9048d05b601d826508ea17ec201816d204e44b4726846d1bd615ba0b6c04f007609942e9803b02ba100c0b6826508ea17ec22f832b100226cc5b38e35033610642358e3d0e8e16741df8567019203e428780d318321e9c3d187a50f261e548a0878e8833))) (q (q (ReplayFast.packedGroup 6 0x201c002401f8a8a083c355401da1021bd2006c41b136900262108bd0800b00141a18008800b003464e8009010a36ec02c8d47000a00746db801f07c236fc1ce8119066e36f41fa8d610762025c09c8575089602446d8401f8232002419282c5065600746db800d193a0cdc6de8f4507623c5c05f401d801205cc004833d003e3584171801d20220ec4006809e803f002400f8d0d010a36ec11d8dc1073e36fc0068c9d0112153a00fc393075500766b883aa801b181c004cdb9001200344fc835b0059003601180fd004235ec0048db91a8e307c64e801f001a0cbc19a8c6d1b7a056c147801d00523434018837b071e0e440308125053a18846df8bdf1b6a1a5411b82868063307c0118c9d001a31b46dc83351b7a0cbc36d856d0aea15cc4ca8517193100a608e83930e861b6a00ec091011236c4686857507260ea2006cd47003e008c07e800d010a36ec6dc82b7004235ec002801d00fe343474581170159008e0048719004235ec8628156801b0f8441480099b723584014800907ce164a004c0290012351c6b08097010a36ec6dc82b7073600f40108d7b00b200dc85980310c7a2f6476a8c7506d236fc2268d75007203f408b8d0d004601840468067001a36c40d581ed1b5900e6197804901e500c66dc8d611a8e025c0028030806f351c04b80050d6a3914018cef71b7d00a66b08db9010a36ec6a38005193a007c0188037005242ca01bc0311a8e32740048d61012e02146dd8db9056e0e6c02c8005066a36f41348dbf02723bdc31e8bd906d231ac225809103da36c2018d09d1ac100266a38d61012e02146dd8db9073600141bd80311b6e0df4686800918da031c6df40298d6a1adc722861f00fa2052004cd47012e02146dd839b004235ec0028029163a3c5472080fd1aea36f4098833107ce1cd40048634806335841bd8db9006234340df80851b76001401b806b1b7900de1a583aa806335841bd80851b7636e41cd80211af6351c0028c1f16ce045c08e8d75026200c46d88e73193a007c04880371b7a0d2c2f44037866a0f9c02280090c3100c65b380310e5215da010cdbf025e02146dd8d47000a077c6db8027004200dc1978359068232746dc808f008a18740ea40378042077c6db8dbf025e02146dd8d47000a02bc01c8d0d01160df460880950c4a188476a84711d5204cc04c8e6b006e36e46b08c9d0bc2085201cc02103be00e46dc80b31e6e31b201cc073078e00840428dbb1b7e0e740978059183e01d41fa85e11ac2391401c80b10bad02ce6a381df1b6e009c6df812f010a36ec00280d103aa3aec30e80f0815f01cc1e38021010a36ec0ef8db7056a351c0138dbf073a04bc00280af1a1a02cc6dc80d103aa026475d861d17b20d9c16a80f1808a42cc1588c9c816702146dd839d183e01d42f0863d17b204d2057c2b506fa3044353836680eb0c94009807507560e540574075872e0eb403a40af8bf20ec42fd843c813302146dd8dbf073a04bc02c803d01a23cb2039cd4703be36dc0138dbf010a36ec00280731aea026407f844d01e202ba04ac37d1bd101ce1d880211a8e077c6db8027010a36ec6df839d025e016400280b300e6025468680b101ea327401b8ebf0c3a3aa40228c6d0bc202fc19540f5812a0c5a058c08f0f3902560ef8db7010a36ec6df839d025e01646a3808b02120df4058810480e736dc0428dbb1a8e001407a80f31e2e003c04a8073021d02ce0a880fd1a8e077c6db8027010a36ec6df839d025e01640028c9d006e023c0598ebe82a3077c04283ab0a7211bc05e8398804302146dd81df1b6e36fc1ce812f027a01646a38c1f1b7a0f2c0108c9d056635d41a28151152237741a483311b720eac7198ef309a50d2600287ee868b02146dd805903be36dc6df839d025e008464e8d4707960ad4002832f068a14146dc4135826a0d9a159c09901fe113436180f18c9a03c2158cdbf07c6164a0efcdbf056635841588d47012e077c19780851b760e740978059000a112c047805119390ac61f083e905610ace73982b31cf235d2171c3f506790ace64e808f1a8e00dc0428dbb1b7e0e740978059089a03c474f85d685630cf46dc41df837e02146dd8dbf1a8e001401b801f011e0114099861882e70f8419e41519a8e36f41e580851b7600146b08097017a043e686837d0e91041687b8f2c804300dc19b808f1cee0082068c08b011e1e7468640bf89ca10f2058c0050ea1021604280b11a1a0e2c20140b1810a27e405f83e100b6014c0428d47000a327404480b105860fd46df8d61012e04e422583a5099e3702058cc9d07c202c46db80051b7231b420c86190d5e0e843ad40bf816202144fc80bf065e18bc63640bf810a02c46a380d11aea04144fc8c9d1b6e009c00280bf06f60ee2068c053010a351c00290d11ac2025c6df813901a236e41d083e90bc6112a068c08506be18bc2f38488818f3bdc1f486450d6e1d6a058c591010b02c416180851a1a0e2c1b840b1810a3434063802901620e2c03940b19b7e36f46dc8d47016235d404c80851a1a001407e834902e636da063cdbf010a34346de835f183e32742198091011e36c46bd838b0bd6077c6dc8335018e04742b883ae818f0f8c6a3800516ce1ab46db83cb01a23d6a058c0851a1a36fc1c58dbd1a8e00148578e7d1c960dc408b8db71b72) (ReplayFast.packedGroup 6 0x22408a8951013a05e408a809f00d211b42e1824101160bfa034c3bf077a05a4034801a82330104300409f822a027c5628115013e2bcc0458451205212a4294811916fd027e0e18bb70116045453e81c305b606442c3841f0b961cc437e84b102ee027c39d86a52052393c3478519022a02244a889ab1f0a27da0e1c09f011604540e18a77134a091430b89f0848b10a408a89a51c1e1cec3528179155e091455882a713e1091668d89bd13e1070e0e1808b09522dfa0e1c09f20520914157409fa052022c08a817901c202242e18a4d038609dc51889231336288c29486f70a6a16bc79285c5148e1cc439b86c5013e0e048a58a4a84ef04540708bb71481070e04580e10b8629348148115146a1d6457985291c9d022e0e182ad011604540708a4101c209dc527408b81c20a2c0e18115013a170c519808b14a22edc52142ad855a02720e1c09d03860ab607085c301150a9e139860e84ef16b41fb840d171d070e1458245205204542d28fc10b8e1cc477f81c304ee0a9c2ee909113562acc55b8ead076a12aa153c11513ed091608a827305660912145c2a705160ab415889c9176e26d2158c2b104e60ace5018bb714290ac62d79029038714a40e19181178d070e814852905ba070a156d16701390a2e04e9167054e03841458a62854f038408a8a41013a459c08a82a713562b447c5872f1cbe35bc4fb42a789ce045405b82a720520454341914313550a9e08a824584e627da044c2a7022a43142e182b1054e091429581bb055a1cc437e808885630a9c08a852b037605ec862866514aa1ae2153c52b03761c1c12282a7059e0ab439886fd18c90ab62e584071cca209a153c4a9048a11b40dd89dd2259022623684a9150205dc25a82cf01122a4a14ec2650635091614e90c52116091214ec0e1022a091413c8a6301c22904145cbb7149d0916814852b0675023e0478177048a14a414e828b04fa1322145c24511ba023c0bb852908c20a2a14ec24510ce14a4047817708d20a2e33286b8848b25ec0478177166e29a447181470515047e7d68fff2042091408f8a6711c220dc4bc828b840a1ccc81c87b2823f262c7ff8fad0ad2169c32d86b3209a03a45ac828b145a228c08f84e714e10a2e7ff85690b4e17b4352803d0e6509168108569048a2b3451f894f0b4e3e32134c28b054d09466a78d67019e32a2122c8bd147e051c561424182e20eaa0f3c171007605c40f38241018603542368e6704ca0a347138c5504a206bc122425188da399c0b886df21b5091623683bb02e20a7469a42419d960eaa0f3c46d1cce0eec63d8171040e180466581af03ce004c15e82450581079e1dd8c7b02e201a418441af82b62f6a0b8c34d13c505a600c8535094a06dc12040c3877616fc11180c3086a05a42cb917082d33c640d7822302e2030c4f185bf0776236c4c341038bfe3932061c171018605a427b40c39e32060c11185bf0776040c0f382510186097423583dd0a820e4c1fe41e783ce088c84241038776088c0f38be502e20c241ee81af03ce088c1dd8be502e20c24081425183ce088c71d82230462094426c41e79e320eec2f9862d047a079c12590df07b9079e78c83bb0be60ab40b882b1002e18b42cb85f10b7e13740f981f903ce0f7472a826922e50ac62df8449176245cc3168268855b17cc1dd832307ba0eec78c85f31f5205c418481af1c9205f4028918500de0f3a14ed13f18f50a1e250832684d73f84134c23d1cfe021a0b8c2231769012e025823c82d3088c0d783bb086e09a40b482fd05e20bdc0b885ef0b2e18fc2708b49064e0d520b8c16904d210dc18141699cce09a421b8223035e16fc1dd85f70be611ac2368e3b057e05a427482ed055905a62538169002205c2134c4371f9a17d42dc42458ad60ea2120c3710a2906be2ef83bb1c46128c1118803032606bc5d882b9086a0c9a0d7c5df0776388c1118193035d03a624780e884773dfc59141e583ea07bc0f2422f9c6e337a10ac4bd1809028605088a11831082e027862283db13ec27b8553105d077e46e88cf08e2234a06bc0d718fe32aa06bc0d706ed04e63ca87910f5204e43d241d5954a082480641d1830a08ba0dfc437087612e20d5c311222906962ee82730e2105ce13d8727229d0546076869a8273083c4154135992e36240ce8d7c8267169c3924125841e039200fc51b003d04760c28c248233108c72740f58b4e03d2087c53d0cad042629a8244820f11b417440d188d20342063c45b018d02fe13c80be820b08dc08a410188b2243a07fc5dd11f503d628e824081e7116408340f18a4a0692072c5250ac50346296860c818f147c46140bf8a4e0742059c96320d102c6019867c815f00cc41240ad88422bac16e8f68813f149430986bd0d66382c16b848d0b09026677f868d0061025e2e387310e6e19dc30986ed099a082a04ac807006d02462e98ca8811f0dec356408da18a0382045c26523210226235919b17ea03ec7eb40859d6a05dc78c407f88c209aa03ec0ab02860392039c073114e1e6a03ac03b150101ce3d588ad084a2322035c499097d019e04d8aa680c30d4c656404994764582022c8df020224e201eca75168a051c4774039864216ec20284ff0b3216744414037831e0012018c3b70f3d00b64e989cf0a8a2742014c86f1f35008e84a8cb88043)) (q (ReplayFast.packedGroup 6 0x6041ab86be80af124c2a28da080ab149412482cf0e160c4c61a405384ea0e0a000c05300f6000402a873100ae171c2d58785093a16b42ef877916e6026a029c0830002015439880810b8e15f40298bf30f05020e3b0800100aa1cc402b85c70b5a172c3bc80c301490166132800480af000402a873121ba1da202ac05901061dac3478001098a1e0c37e808100aa015c13982710b12087c2c08233032600040bb817d09623c8c70482cf1e2e1dca041c0830cee0204000805300ae026c0bb80a7212e1d72053c6770102014c02b827303961d8202cc77500b201543468b690ef9020e3c186770102014c684876080f71e1c0538083000201ec0bb86ac814f020c000878716d61c3c78486e90b9638342038827059e1a2c052c775084e1d4a041c7870002016402980830e1e1c4c78486cb0b8e172c3c185ab104e1e14052877309be1e245c5877e814b101c00084e307ae1dc4211877481070004040805900a6015c041851b0f0614242be85c70e6219dc05f84c50ec1020e3c480830f0a137c3c140838002020402c80570b56124c2e385090f061cc4290851f0ca61d843b9877f0b1a2dc43ab40818ede43143b4808100021d4c715877e81031dbc040808300024314070878281071cc48628001098a1a3c33b876b000200ec04d81770ec20154029805704ea09c40e982210a5a1d941d3876281031dbc041800101c21e0c00084c50ec21cc433b8527014a05dc04040a58002038404d8782810743143b7408180a6015c0e7407b9d6a2f2c5b540018ed600043ab877f00f61e3402a80530ca23fe43b4407b82321dba003c5a71e9d00063c681191ff21dac00080070ede0a34155805500b2014c02b82730ec21da4140826d1aee3484348811b029e1b2405f87890bf6317c590878316d61e1a003c77f00ae01ec040800700a6347408b8d85017a1dba040c07b000202043c280a700aa016402980570efe061c3b787610ed6177413786910d261a3c0a786c90d3a02fc3c48d1b0f0e148428482950af211fc2f6408180f6001c040800100a6015c3b080c1018a34540528082818b1dbc029805703e2081468840c18ed6177400087610ede061c02a805300ae046c7338bb320521dd405385a904de1a44349814f0bda02fc28c830f0f1102961308d128103130403d800700a6015c196877f0ef202940408d16814b1dbc08b80a7014a015c6bf80bd829a1d4a053cff9010502967fc828c81030fa48688cea80f701ec04040838ede1dac1408768810300040c8407b80f607e40fa80530102020c2728785048a0d0c5e6408383ea0ec402984e9068609143c2407b8002001c053850d1dea02942d185b70179001e00381f90002001c03d8beb037101ee02a805300f60204680407b800e142c0fa805500a601ec0408cef010633fc240877e8107015402985d319e9020685c838b09e20eaa03dcbdd00aa014c03d85fb09ca13c48308785179a33c468184c319f501ee85c83b109d205e2003cee3000e01ec85c838b0a5e283a03dcee300020312003cee30ace42e2000c00100f6014c02c80571a32001c0fb8d20800f016403d80530002077469380db19fa39e46768d2517422e8c00380830102015405e83e10c821dbc3b5877d0ee63f0c3ba81c3050209cc1db80c1203e442c11241dd800201ec02c805300ae07e468c40db80020164029807b174a409c3c4858d1a4a2e8c05e86410ede1dac3be8783205209cc06d854c80f70774029800100ae34747718b95172e02f43bf876f0ed61df403d827308ae036c2c690270f0615343c441dd8002014c0fc81dd0b6e16d43c2832d03ea02f412241dd83ee077405280a70a02177c7e741dd800201540298cf70ede1dac140876904c233d205ec7790efe11c43be4001817a3d2c0008bdd0bf63934814806f0ed61dbc3b98775038609cc2d486610a5214fc3c141c38efa036e77486e100aa016402b84530ed61dbc2c5905e800300042fd80bd8efe01bc02a805900a61dcc05e86410f121df43ba8b8b0dce2da205ec05500b2014c3c4877d0ef22e2c373864e80f739e472585b71d9e11e2000c117023601bc07e820703863b942fc81e303c2077403d837500b2015c6e78d8100b2015c6a68001017a0364652407b83ba078402c805700f610e486890b91b9e35346c08d65019a000203dc1dd03c242e402c80571b9e35346c08dd501b6000602c80571a9a01ec003800101023094746828d0522374a122cd0f1a52130c69141c380b2014c5ee81c30a022e920e1c06f176607dc1ba80868323059c57b81b882f31e1402a805300ae33cc0fa81f919e2340c261834319f504663c685fd04c6076c7fc874b0f0a00dc3b4409f802e23645fa405b8a7a177c6659162808312a42e1809d02f20454045809f08da06442948041048201a418c82cf1ede0464230842900b6172a08cc08b0b8603840bc8041013e027408a824100d20c640c88529059e3c9429a8fd5142a171c398873b0dfa1a3c35284b502ee046452e8f85138904662e180e102f2010404f809d08da04641034041832214a404480e1013a027c04581c3124e23f449b85af05ae171c792873712d6184c020896f041e158a0e1c1910112038404f808b08c2070c47a88f1055d070e2d7809d127e1184294846d05ae10a42e3805b8e621ce436286d5070a41d402d8c0a8323) (ReplayFast.packedGroup 6 0x98400a85bd0fc9005672e82610fca00cc0288223097a005424d83050e9a02bc1c99184802b12f4007802502fa005485d838721a5009601982230292062c12e84a106dd005672e84bd0066003c111817d002a434c5f3849f010e092c1b740158446036c13080c3088a1d1a007c015005e014415d8f3b044600940078be70465003e15d832505760144012906d001e088c19384950936030c0388dea804b038411e4015805e0aec143801500a20aec79d82230096009479883f907ea09ac2d140258096005400882bb1e76088c0268075060e0c2c71688e504c2110c88d8e49010e182423d802506d501d600a83d31c92168c1188083010d013602680750b9239947984075802a004415d830b1c5a309415d801500220c2c7168074809b034c00882bb1e76088c193819504b609740708ec5002a004415d8f3b04460c9c1928195210a096c185826110962b8c04d404b802a004415d8f3b04462ab41938325032a200c1fc830b08be2b8c0fb8174805f088c0178019002e004c16182c5058e012c04380e2809700bc16382c50026005c00c8223009a02a402580e390321f2419540a98586005c111824f049a264c041c36301f6182411c80e308f500be0418325064e013c070802f00e7088c26584d707f243ba01ac26100e900be0418327009e0c940708223005e00d403980a901e63bc403840f3875a0ff2054c03b010609845404073810600bc01d832500e602a40ad8fe280e700d4041802f00760934193804f064a03841118157015229e400d911b052619940394035810600bc0278035020a00ec0418223005e0c9477e80f302ae013c13081830cca01cc1f780a187ba111a039c24d04fe098401d8bab0142034c039884b0f1e18443ca41058076020c111802f064a0c9c1268efd01e6055c02780e104c217dc22a83b109be07dc1fe8d1b0cca2b4c26583f30776041405080d3116601cc848884a820b11541308edd088e41a450c80a11096237c84840f384662f041b0402f864a00bc02780e1044603ec1e181c680e3220c24a818a805f098401d832500e202a400d802f150101c601d801107560e540ad8293024201c2070c311089218c48418123230a093423d836301c208e4071c1311199038674d81ff02522df2041cf3b064e0c94027823d010600ec817408384460964041825681833d0c0f240bf96162d1447780f31441029e5348957149d002e0a3800a8117063c05e401f81162cc47fc80a701162cc400f84e91529029e4e08b2b014e29640458b31003e2a54506828104e635bc343869f1e2213c4597408b803e2a5404585ab165602fc4b3808909c62c9a05fc08b0b5e2704587801f152a13140b880e1164d022e00f8a95017e05dc04d8b271e32022a05fc01f152a02fc59380890116259c2e382230e621bf475a8b2d0bbe03045978523181a3884595848d0b7a168c06280db01c32b9c08c90c514b1036e0c98e08818b05f40ca81b71d410306593801f152a0e9c00f8a951576139c2948f91165502fe00f8a95017e13144b385271891007e0608b27003e2cc4062808912cd0316060801f065e00ec52c80db1382088c59880e10b961ce432387370cd620b402180c511a6050c3eb80e304fe02d454081770346063487784f6818b007c06d89c1065e00ec52c80c515ce030c111819308da08cc0be84451ee9036e0608b27003e2cc407085cb0e621bf419782370b5e041404e8abb0a523bbc573831d027d030600f8b3101c2172c39b866b065e20b4021809b007613140bb8a590432259a00fc54b09ca2f1400f8b27165603841978ff91382063c01d8a590042013c06080f915ce16dc2e983bb0c4639b4650401f865e00ec00f402380462f345cd401f89d62cbc4168043165603841978a5901b627040c7801f165a210c01b85d3009e328206dc4eb023a036a048c09119550386416842b1649030608c8a95022e05dc060817b12ce2c9420e80e1105a0cfc10b8aba8233030427880c4822f045c062c0c51661045e06083c70952046c54a82db0232045c4698a95105a010c2e981c5047a0bd4657411b89e2030208cc0c105b6045c08c86d30d6612c424784e51655046620382db12e220b208bc5fb09ca16e459589c1091e063c25887050cda2f140d140e1818a2cc4060817711a609ec1478c25138213945958a0d0b62063c1108281219e2302062cb25083e172c39c86d5018a3c3c41640c5878e40a2060cb2f01822cc4291882d084e403a060c0c5165e148c14780e10bca160c592811711a620b40a680c11d4e259c34e86fd026d045e592828f01fa051c416815d01562eba070c3c7205203841398a0c81c32c94597820f02661a747f6882c81b703044b340c5965e083c55d82dd0a4603140bb8c68818b2cbc1078ab90a46169c61289c121ce2832060ca59037608745978b250a4e09e4102882d029a3fb434e80c1018a29540ae8bf717f24012062c261138209e41028b251fda1a7437e814d0a4e031457390290b52069450640c5837e11b41ef8ecd15420b3c0bb84b5164d03066218c411b0e198c0ae831b2051029e11b80a71662076c052818f1655029e01d823701c22c9c262809b12ce05dc05380bd017f13b459740bd84123b6486e40a7846e0384593803b031e138c59540a584c6076c010408387f2136a040c12d09f101ee17b85610312)))) (q (q (q (ReplayFast.packedGroup 6 0x11c08b9158825b23bc00f8a75168a00f451080ed0d362754007804716161954425411f82fa2bda08cc20f03ad03460239028815f0f44054c00f0015018e0548b451072018c02380250e623bfc5798b1718762372054cff900c702a4146815d126a018a054c047051a2bcc0ae906503be24d40558d571a7e182c06f4063a19e3652023c2f308d60d5c1ef4023804a1cdc33585c30426167c10781a68017047404d8189015e00ec2e180350016210c25e88e90152137c06885670aea011c132815d000a214c46a8063033a008a068cbcd1d45002e00580a981520ea2005c0d1023a137c2e18155001502a608e80a9023d0346054811d013602bc262811901a1047e26280af013604660c488870461034601d8119006a04742628a4f0846171439b86130e621b1433b85c3023e0554068411f813605dc05784c5007600d4115811f124228f44978096823f14c424b84c508ca0b542008585138d02a62e1831c801700d4054803b023a1314332809b02ee047c0058fdf0b8e1ce436a886707b225ca091cac522d2254208fc03b023a1314332809b02ee002c4ae40d19482293c49988a505aa034208ec04101c1046e1418034823316bc4cf40e1823200ec08d811d01c211b40f38ff11f82101c2e387310d1e273408f813d1ea6285a08fc12101ce3fcc50b411d8076038401d85c3053a046208dc03b14d1038607089cc8233170c01d80351022099441e81c50086111c65a411783ce1112088c4eb07510416215803482033b5401940f9801e03e207dc2db006903de0bd821881e71ab479388b881c704445678eb515a9038611b809d14d208dc04e88e313c216bc88e8f7916f5036e0478ace81af052c24540d380f6003a059cac913d1016657480890f6d012e4328662806b003c01d8a2f00960164272803501a62a742d389a3154a083c29190e713dd00d601a828f2052453405940d38096138402c40359532012c02c88af006a138454e4035828e00d4231910d000e034c55240079d4e1a9400340d389ca0162059c0590c82013c3fe84b90196091a025c04b153d00d613d80348097003c01d80d3153a13044d1818f01ae0a34059804a81a700ec02c84eb13de2a94517820f04e6034a059c00f1e8600843fe804f0e8a327c6a480dd1b89012e00780590166012c11940d7801e12b2069c82b0167003c4d1405980b200ec517827313dd02be01d800f01a901660078aa709a20164553800f16fd025e26384cd15150166553803b001e131404d8177012e247c4cc85af00b22a9417c90dd0a861cc4856867706510166007803b012e266426f88431452063c02c4097954e026c0bb84c5001e025c552815509be002c49f4097813605dc262800f127e268c2d780968153108c82d40a182023f1c570409f8bb6117433140839eb21212005cfdf040a027c7c580830e7621d400589c8813f2a7c59d88e708523c82041d0131cb23e2a03ac18509da13ac2bd8075021e003c13281d080eb13b41d5404d83b214b40264073804a1cc42d286830cc500962e58025104d019e11180c501b501362938ad8804b0134061807100e600940334073809a030c2e5842d00e61f14044883c80e70094038c5cb0b8e16ac59d842d10810096271802480cf2cdc028c08912e5013617585ca8097063c260859b0b2a16847368005043e16c401d84b9095a08fc34485d30d8206ac1fd400180023742024c0010c65011600085d680670004796401ba0ce08241078932801f00cc00d84c5001e2a740128045104e2a3c2d6822315462f8c81b401b801e00945478e5d0ffa00ec0198e130e761a9402288270b5a09847fa844500362a7404d862d0976059c311804902aa104c0ae893f0e66360c51589d68093443449d860116f22f1a012c045001e2a8c78c8177001e012454e80451cba1ff4130803b1d6a1acc39b8aa7004a172c0618af080933974130800f00ce012424a84df001e00ec3168185043a075423d8b728093003c72e826109ee2a9c04d803b001e397413087fd09f213dc0aa841302ba18b425b836516e501160078e5d0ffa098401d80451e3218b40248a8f009613e427b815516ee2a5c222815d082604d2025c0491cba3c6431680450bbe003c3fe8261044600ec2de849d0b46012c27d8185182e08740ea82a10886035c16582550789012e24e886c80933c6402285df1cba09842df804909ee13ec0f6849d0aa613740fb80728093177c1118189030212dc40c40459cba09840fe81f5215a07b201ac03b145d00ce7fc800f154d00a629185a7041e05ca012c93f154612445048a2e8037022449f401582f62d42007ce5d04c2005400785990be6028400a8e5d04c2003c2f980b30415003e72e8261002a006c00786f3175641a2007c01b007600940ae90cf001d009672e8261004a0eac01d846f0e8613ec25d9162804b00d472e400f802a003c027816c803739741308015001e088c2228447018638ec1198445088e101c3168ee10076140c0ae85031f5a3e240bb803b096e13dc08f80f71006169404785cb0092011443d8bba802b3c6c111800f002a0094119801b049a437c00d826109f600cc2de8223057e08540b0802908d61594114818b00963dd200dc0330b7a0144111823d057e085414f809f0452006a025c0c3088900be81d8232805300cc01440259e36059200acf191cba) (ReplayFast.packedGroup 6 0x1042e180a9218a139c8b18a69169e19948a888e28017000424e85df1f6601b4020800b0152139c0118afb159e25ec44d8b4e804701b4046400b800212742ef81691032060c356400180460004031800b01360bdc02881811c1245ba031c00100c601b627180a880c7008c8148ad30172018c04e806d12fa02ea031c0b9004600042628fdf00da03444c28063131103465698fdf2052034450e827513062f1a068cfdf2052148403189b104ea287a05cc023000202e4276800a817745d44d840b995a640a42d280710e6202e433184c5060102e6262894a80c702e417d4023a18a000404d84bb01aa0004262802308aa018c7e881870175018e22a84c50152035401287310b4a11bc1d380d08047000426280a901aa009439885a50046018c02383a72052034656986651306198a031c0230002026c0c08051098a02a40318665098a03547e880bb804a1cc42d28ad30cc5008e0118001015e131429f902915a6035401287310b4a252c0c386628047035400080af013605dc05485c31d0e0e9c8b1800300460d5c31140b98a8a0be204ec4c500010266023800a80030004039c07300822cdc471883d028a10b42e587390daa010459b80a9008e41d45674073808200fe59b8afb11c620f4019c41f0b96007639c86d50a1d00060398041007e02645a58b4f013a285c02089cd21ba1cc43468b3701520cbc147801f00022bec02381e7159e04d458d400188ae01044e690dd0e621e0407e841f01122b3c03f841f0082273486e872f04421ce436a86d90e6e184c4fa8acf0066039467290a71636084405c80bb003a00046b9409da18a01ca04cc041142e01044bd827512ea02a40209161013242440688faa80e700fc03980a9008e01045a58a69169e2ba44474073807e035401287370c2601045678a69024a2d3a01fc0a9074e01cc020803f142e035404e804114d20094398804122c21694139913b0cc502760208faa811b010459b407380822cdc039808d218a007c01287310d1a3bfc37e8177008245842d28457013237bc04e8a1715f609cc01880e30cc502760208a688133010420388271cca2ba2046c0d5003e023c02089cd1696285c57d8221076e315c2738b4680e702a40468073015201048b080992336027204cc073015201048b08099013b40a448980410c2a285a04ccbf508da011c4a1407381520104012873101324314023917900e5026604c80250e6201048b085a52052198c8629178813302a4046c3a7116502160208b37010701040a6873312f501ce02091610b4a22cc7d5866280db0e9c0054063a0520bdc75e40518312026a020c05100c601b402085a115121ab2020c04100da01cc29480250e621bf40548083218a018c3568177095e12345eb82231f7a17cc22a85a30d7216f423b408388da3ef48cd4073811a01cc291806301060274356887b004a05dc39886b90dfa03cc02885350bbe01cc291806301061ab40bb887b0d7211542ae85f90b861802041c041044601b4236805100e6157403185c301062b5430082068107009481a873080e701cc036806300a2020c0428a41011f021c081408580e6018c0468a3c8107027403182d100e7018c0368241156e2b14405814d1626007a036c04100da009439886fd02ee431439c86d500c601cc0668a411016109c8148f0f158901ce8628a4f23420094398806d02ee28ec0318ab306a22bca036c6ad00c702a41d3806300a2045401287310dfa088c054804700da020c04290c50b4a40a40394085802e11bc037909a81072f8c75a406d80da045401287310dfa0212039c89f15a63c2439884a901061812036c06300a202a408a806d074e02a4023902915a6009439884a9218a227c039808382663f4a036c42f04be06ba031c0a9074e12a42e184f300a2018c0c1806d0211018e0288115044616f424e85df0b46031445590c50bbe01442a085c322c602a40239029003e176c39e844100c60fac8678f6d0fda020a044c457083e0262028c08d011201440c384a90b861694054855712e6010401287310e721cec1a886d50d4a24cc4a880472052198c091851910c625d42ef916280a304a4044886702520144254808f01520274012873b0d4a1ce436a80891266048e2e18123008e25743e183d8825302242ab812f095201040948187044604dc04484a90b4a04aa09bc46d13ba08ca097c3a7015104ae43282970cc504a639880250081042e1a38dec81df011c05440cd8a52190a05ad029178d024e16a8034810f024c2f880b503d63a0404340b58be2024c789806f1d02054c74085df0c52163c2cc8365016a39e41a78363019a08f4832829906e6101205ac01f0bbe3a0c37f40939d0e021e11e8093010e177c1ba85f30bbe01bc144909a81270a6c14c8129119a11ea022c00f025500e66ee8ecd1cc60b34085918f151100ce1f0811d007227343c08acf0b5e279c2e287310e6e1ce477f868d0c261b5467280e5214e41d44028547025e024c46d8033008a2bec74b867308fa30f40778fe68073146c2ec8fab007225ec13a8912807313f44e682210b5e2b3c06a811d0a3617640b88afb1826107c2e287310e6e1a343098ce5007e20140be81830072007c05a8fe704ce30aa09ac01f0816311208bc117027a2f6a098c71f0ac5045e00f811706f22d14585845701321bc462d411780de)) (q (ReplayFast.packedGroup 6 0x25e01d803c811f00ec0478023036a023c01186c70a76155410683ff0a26128c2378370811f0e9c10d853b011e45240fb815916d9023e040857b00021244047801f006e00fc056804c811b453c040400180022d42045c001022d0226000812c810b00043f9401580020052041c001017d0206000884a80ff000411d403d800200f203cc00116b101de00082a480e700044104071800223da036c001122d01ae0008ffe80d30004498406780023fda031c001199d017e0008e2680bb00047f7405b80021e2a02cc00114e901460008b5e809b000456d404b80022882020c001164500fe0008b44806f00045854025800223ba011c00116b9007600082cf05ba2d440c284e3079230bc040401b80022752006c0011315002e29e82ef00d5000600684c5008220f4046800115f6107c814800b168e3e2c39c86d500363c3c534401b801600742e185ff09e50006054801b001a0004023806904a5007600d800d0002177c68383af001a00042ef801b1a0e14d40da8555141d003601180250082003438a801d0036002c00085df168e2d3c4e68a170a5e185c13a8a691f1617fc1f88731132a00fa011c0250082003438a801d023a002c7ef801b0a4e008c0bb919b142e09d405a4025801a01044bd40238412003400e800b00822d1c01189cc801b007400d800b0002170c0128ccb013605dc150835f006e11bc04c880912ee01c400f87310d1a2434151812101ce2da4006895d161202f44da4037803602bc02580370b86006c665809b02ee00744ae800b04ea263c500808b13f9012e01b800b00e21cdc309804b04ea013407889f6809b006c13a85c31996287a025c5c30036332c4c4801b0002009481485c3001601c439c86d50e5e397c39b86130e621b14150835f051e007407e895112e6260448e89070ebe1f0c1f690a7171601fc6728e1b05be035c09d805f0a92040201bc01b000240a42e18ccb001601c439b86130e6219dc04d8177003a00dc04b8557009a26c201bc5c30036332c005801d1fbe013447c8bc6804b000400d85c300b6007400d853f00163f7c05790290d0601340c38bc6803b006c01b853f003600dc000801d08de1b1c012873b0d4a01045348085107900fe02085a51352012a00ec041218a45e438a801d004a1cec35287310b4a40a433182e10b6600fc2968083125100fe0208085146d00de8628037007e007402091791352031201fc5c3003600042ef8533218a458a01bc001075e202400d85df0b8601448448ef904be180200ec0ef0036170c00e8ccb08da02a44ee919a803b002c2e184f3015e006e000801d00e614c424b801b04be14dc134401b807e01cc2628037000201e400e80251e12169410e80590cca006c7d686050bba24145cc4059807e01cc01b84c5009900fe00e90c5006e00fc00e84c5008222d402080250e721b5443e805901862c442058485166d0166020887d15d2449201fc037007e02ec27680a8807f007412f8e5d003900de0978041006e13140548047007d00de00080a9008e007401287310d1a3c242ef85a52052007c2ed8037092e026c1ed8b7306be016402e8cd90fda028202ec9731852258202cc1c911b900de02085a5169e25ec66c88e2806700cc4bf820f125500ce102820914d5009e102899c8047063c76c8f8a803b01cc04d817700161314054801d11ce219c43a818f017a13b4476401d80e6026c0bb84c5000202a4005801d120e01c413e87310e6e19dc309809709da274a00ec073013605dc00580011086131405485a5003a1f1441c8841031e01c405e8731109200cc1d3880a803b01cc04d8177098a02a42e1802306f2009c0c7801d12e602f42768b42803b002c7ef801d0b8900ce1bd8079199a01745c8402780162c040198b3a8047002c0008843098a026c24b80a90bbe170c60b84ed008e01c439b8613004600dc5ab898101e22b42011c22d1e821702005c027004601b4020800b01c2139c35d807700da010400580e100b2459c574806d0046009c020800b01c2139c068405980ce009e011806d0082002c07080010b86011c01380b3222e1cc439b868d0c26016405185431dda018a02cd02906be007c20589e4804f008c0368041001603840238059000214cc01185bb00da010400580e106423f6c2a184e7222e1cdc3098062804701b4020800b01c20cbc0008023008e40a450b89cd166e2bec86e841f0e621ce436a84830d1a3bfc20f837b09fa010400f847301123c2c80c88e3004e03b4172409d893a058a011c00100da010400580e109ce12742e1802300ce3ddc2a18b4f139a2b3c5fd90dc80cf01b4020800b20d62c6c2e387dd00cd008e24e81f50ab235a2005c223004601b4005809d0172010458880d180822b3c4bd8eaf169d031602086bb004a1cc42d287150cc502ee02080da8173139c054409d8152011c8148001001612742de85df0b460ecc01287310d1a01b4020801f0816113c1af887e80c725ec2638b4e80470004005802500da010401180631592019e39c86d50082102c3bd8b3680c712742de85df00ce168a011c001001601b429a849d0b7a177c2d183b3004a1ce436a87310d1a01042e18067218a40a4564801f0816113c1af8eed22c62cdc5348feb11c5002e000849d0b7a177c2d1800b018a064c40c400b8016008c0008533004a1cec352806d0bbe) (ReplayFast.packedGroup 6 0x32d200dc0090046000488e8009005e444407d89350152005488f84e5009e08f465a8caf0b9e0c140138d070162006a013cbd1004e24d200ac0010012013c11e911d126a130427a85fb002a00bc8888bd101f6010c65783050a723894013cb4102ba05140558c7c802b1304004832b0029008e0218bd0801324d4011910f005e4444004800109d2447c403843909e2009c10e81f31be60c7c2174027800213a440384391b523a1c847402387c200045e8802709e208d411885a10b36165411380c90046060c71f815b1a79008e11a821d22ee4464015802304a1009e00084e9012a447a012ce071e8d008e1048026803b00740118cbd017237ea011c0b3006a32fa00ecdf9197602ec6fb401b843a447488c817b1b46005e1048f1e802b013c007803b081e2f440218cb0802732b46d3819f1bad0036000846b001a13c41d7400d800200bc25c80010bea1752005cff90003002c0178001001a01ec086895f01f20742006c001002a002c03d80d3001a00bc13286f300250056005800100f6006a000c00b001a012c00a8025007e00bc02080990002169c039801d009a14a403586610dc2005a00ac01d001600541ab8038802b002c006802f001e0054146808101f2036200ec00b008e00bc8bd80f90461006e18d802f01f1005e852801e802b00340504013801a002c017844501850036862803b002e0054009808f00190056005807b008e466c0838014802f002c00b803b00f62aa404784f2802f005c3da803b001b0204005804700f600042d3807100d6003200bc013001637bc01d4013801600ec03d80470026466c00ad191045a04da009c025007e002c040802f0082006c0258203003d003604c800b005e01040128085007e012c20a90b68017002c01b85a90026003481480170089002e00a803b0016138c005854300a2006c01b85a90026003481480450aba01e4031818f215a06a4035804b04ea00740bb8911009a015401f401d8412068423a8a8a8017014400d8013001a0114000800b074601e2005c013017e000401b85a9008a00341049029001601ac0258275039a008c24e83c1002602fc00085432052002c5f680771c85005e03580530095004e00a90c5006e005c0bb81850002004c02680cd0e061b2c03b801d0046031c00f401d802e06140008177008a004c02680cd0e061b3c005803f036601042ae86fd0e3e157c2a1809d09e5005e00d8045002a005c16c8001002600dc026801d19ca0de489a401d8a8600dc009804d08ca005416c800100ee1304022855d06f200742bf807f1d4a0274011401d807e00dc232805b01020de467186f1214e41d4866814b0282012c02482210d2e1a642a880f508120edc23e4017802601142ae800b00f240a400b8001091e006c02680770dd6036c2a1806306be14d4288401780f2007400b801a803b005401d80450aba03140314017802a00ec81480450026157401b804d06f23394375871f0b0e3bfc1e6867f0039004e00985a9006d004e0258013004a0264005803f0a0e1bc404083790a1d004e00a803b008a021c683806f007a10bc00b8013003e0b9c82e811306be0b24011803f06f2015c6af80790082057c7994051a18a0052022c037007e02040288421008a02ac00a802500ba0164011405d8bfe023c4bb853f003e013400080bf1d1d016600a808f0096003427e81ad032201741f88ccb000202fc02c405d8dc63a1c1b6405980ee12cc00f4045802a00ec2738079002a0114040808f004a003400f8c3f0da61acc7a3853f00010116040804b0caa007a01ec2a3024d005600a8051006e00f40128059001601ac8a3869d041e023201ec045007a002c01b804d00b2012c035827308ca16a47a6403d80960054022803d00be019c031855b011601a410e84f318a20172033c00f09c600040458023050a003202fc0150bbe14cc8b1405d8a7a458a022c01500a100f6025805920520a3402f80150016099462980671c5d0056025803d003e005403a800100d6016401b808b06f2013413982d2807b007c0058037004a026c0414015801a005402e80592052002c01b803f0b52034200ad02900b201b4005800d006e16a4102803d1a36007c0d485db1c3a137c00a403d801a40a402c806d00f200f4000806b01d100f601b85a9001a002c665803d004a1a7404f801e807b332c27680970e65002e005803d0a5a003201ec03d0099002e01e800b009a01442948075000100f6022803d011e022c044403d807a0004295800c807b011405e83a70076003c00f8059004a00f400d8151009502f62c6853f01790116028800b8a4a013428c855d0a46000428d8023008a163406a800a808b157405e400b830a125c2ef8f51021e244400583150fa6220c02240d5892e0f240bf81b701a9036e7008f5e8187057401e8d90805f030c0b8802f00760a3402f808104ca036602780431959035e6c58cad01b2354a06ac1e9071a1452061c4371ae205c406184e50751030e21b8bab0b6e08ba017c0d30b7e030c1dd8223001e40f44f185f3005d03468028080818b0d3412440bf802a003205ec00d0a4e014201ac333006902ee19a803481730cdc01a4043808600d205ac425006902ce1988034815f104401a40a9883a00d201ccaa10071028e139882a8063116401840a1801e017a04dc0ab0101026601f84630049))) (q (q (ReplayFast.packedGroup 6 0x400480151942001c005801103e6025c0024011800200546508011198a001c0258cc9098600da002c0010036001c0258051000a005402f86230382006402e80d305ba330a00ac001000e002c02581f503de3d0c0cb81fb03fa329c6558c9b02de32fc66481bd00e60104007803d1ad20252008c0010036001c005804b002a07bc0cb81fb195600440048cbf018a023c661807f0a82030200ac001000e012c00a803680330004025800700a6017c31180810066032464280ab00c1005665080070016025a003c007001f00240004007800e016c65f40078016000400d8b810096022c03a807300da083c655804703e607bc6648ca10a8a063c4cb89d104e6019c0b584550106001c237806a8003002c02780010aba0114007806d00e202d4021801d009a0064039820f004e027c02381ef030a008c00a8ca0803b00042ae804909e90066005800f00e2010c03680b5008a013c02680730032210c04b8ca08033002c007807300021574038804300da02d4022804f0ab600e42a28cc8801f006402a80190fb2000410782731e221a8430980e5101600042ae802109ea00643ec8273010e013c100800b01a201ec007801d08ce000400c87d904e63c4435186d501523b22010c001003a0134010852300f9008600c87d904e60464000401d817a0066043804f008a010c0158cbe8003021c027800b0032017c000808b0112015a000c05500be024c000804f001601c401680b500860074061802100ee02ac0228c848043019403440198092021c027800b00320084039820100de021403480b880df002c00c802100e6024c420402180160084037808b01262122037c001001601f407d806f0a72021c027800b0402031c04987d90f5a1f2c36880ed003d024e043804f011101f6043804f001601d4049406f80e2010c05a809d00de023403e807701920196022820a8043021c027800b00da02941008539018e005a00cc06500320294000800b00da029c05780a10162035429486fa8033021c027800b0032022c022802110910066027800b0002030c00c8071005a010c05a801d808a330a00cc0010186021c027800b017603ec65d8045003a15d41938de3003206740cb8dc28177021c0278093808a008441e4065801601cc043804f00ca02e405f8001008602ec0618f39197501960058073010e013c03280010186024c65d80431081024e04980ca80cb002c0398087009e022441f400d801a0192016c00d00590356006811a80ff003403f40d3801a0c32033c067040d03460338ef8819b00344d340cb801a29ea036c00d00d903260338d06818f019c71240c5801a1c8a061c00d0609017e006805e810b003404240bf801a204a05ec00d103502ee0068af48173003457f40b3801a2c02058c00d156502be00689b4814f003457d40a5801a2c22050c00d1405027e05a8043013e07cc0278cc8813f013c040409d98ca199c07b408f811e022a04dc09b01be34fc06e8c94813732fc4b68d928047008c02282491c6e45f45da405b8016016a04cc00d00be083c5844017801a005a018c68d1dfe00c400f4097831e00fa04ac545007102460068af30b5240a400589c90ffe43a2015c00d0055023e104806e811b0034814408b950600f2013c04301010036022800d004e0d341ef4089808602d40228cbe8043010c010406580e201b42108078800b01940024045808a0012043c00b09a9012602580490761005e00b88ca8107020c4d5406780ce0012042c017118900b603680fb00e9004e009802c8067004c019408380263eba000c4eb00010206048800080ff004c053407b802604e203cc013126901de0098b4080eb004c88e40738026447a038c01317a101be009911880db004c888406b8026433a034d0270001019e2e8800080cb1734000406380262902030c0131139017e0098a4e80bb004c51c405b80260a3202cc01302b9015e00987e880ab004c3f5405380261f9a028c01314c901362708000809713a4000404989ca0002023c013043901162e980008083004c499403f8026267a01ec01314e500ee0098a688073004c5374037802629b201ac01314c500be009815a805702d40828af2804f00bc011c0f90009003e0098001000a003c02784d5097224d441c8043005e2bcc2e98021816a32fa00bc01715f6006e00084ef082d005e57980170026148c527827b00c9005e0098a4f028e0004009800504c22c24278815d1036013c26a804322223252009c01b000100160008ff9000900262788000800b00040028009002e1352004c28d000b00040048021009e008c00281ef0026066c7a14023809e00246018060804300042748001001200ac0658d6b004217f41ea80a500460aa40f98df101d6002442084c3021500860ad8027004100ae000802b09d200864398020805b1fac1078848805700042b7815b051a009e004860b01ad008e00089f907a900260008009003700ec00bc35707a900560c7802c8013002c0008009002a13bc027401580022f44004801509de010a00ac009002e2efc1ae81d10362005200bc001001213ac10e9119002e32a200ac0010222002600089350012013c11e8015223e139400d910f015e008c5e88043196a173c01383390635009e0048bd10086013c49a8b4102ba05146494023926a002400d910f015e013c5e8843f0086) (ReplayFast.packedGroup 4 0x454c483401fa2aa009a00ec00b0f9645543e24013800e000c006820f0016047c0cb801300461f2a009c013008a002c046806b00b235f4600818f005221d2009c01b0aba005c210801c801b005c0058055007e0e8c020811f032e00342108034801b002c01f818f008a01ac002c0591af9000e00d800700160014001800d0026008400f805f007e16c40c783a300820324031807f08ca1f8c5dc8ce3019e1c0c34286cf1e7e090a00fc20f003e0094013c00b120e028c48e401f8026123c00580c9004e02bc06689ab05ba066400f40278192083c009848f0146007e00f80a113ee02b450a40138aba002c02a87cb0026008e05187d8804300842ae800b00be026405780a30141008600d855d084200d400ec091142900562108b42801b000400a800d0033002401e4015800200460048848801b00140018007001a003c5a1400d8b4e002c0a6808d19ce003c4e98989019202dc0d28a1e800f0014003800f16ad001e00d8037168e000c291820f000e04c400d8b47001a02cc6718ad10062031c299898116aa0a1450d4007800e2cea006c01b000202cc2d48037168e002c4e788e708ce00245ab852301fe286a003c0010096210421080b2800b001c005800500b600340178c9509023302003c00b000a101c41c807900b600bc04d4005808a)) (q (ReplayFast.packedGroup 2 0x402580070006000400d800b139a00ec0048b4f041e028c50b40038002003400c8001001a004400680070006002c009811f032e001400789d2800b063c002800f11d9001600b8143001e0054022800480270004009915500122622009c001001600244e9400d8006001c005800d041e004c00e801f10ea) (ReplayFast.packedGroup 0 0xc16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27716 : (runProg 6 (evenMask 217) (s27716,get4 s27716 0) p27716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h87 h90 h93 h94 h104 h109 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u111 := (R (R (R (R (R Z2451 u79 79) u103 103) u109 109) u112 112) u127 127)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s27716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4850 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1177 87),(R Z5548 u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2239,Z6335,Z2239,Z2239⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u7 Z308 7),(R (R Z4972 u93 93) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1554,(R Z5665 u112 112),Z1554,Z1554⟩,⟨Z2461,(R (R Z6738 u28 28) u74 74),Z2461,Z2461⟩,Z3550⟩,⟨⟨Z654,Z5217,Z654,Z654⟩,⟨Z1757,(R (R Z5782 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2732,(R Z6929 u111 111),Z2732,Z2732⟩,Z3780⟩,⟨⟨(R u90 Z899 90),(R (R Z5306 u63 63) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1945 u40 40),Z6015,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2941 57),Z7428,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4870 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6416,Z2255,Z2255⟩,Z3372⟩,⟨⟨(R u65 Z427 65),Z4988,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1650,Z5702,Z1650,Z1650⟩,⟨(R u121 Z2548 121),Z6814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5236,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1799,(R (R Z5815 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u62 Z2781 62),Z7003,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3828⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5447 u112 112),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6077,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7508,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4744 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1364 u28 28),(R (R Z5607 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6493 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3427⟩,⟨⟨Z519,Z5012,Z519,Z519⟩,⟨(R u65 Z1695 65),(R Z5735 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6853 u111 111),Z2613,Z2613⟩,Z3666⟩,⟨⟨Z765,Z5258,Z765,Z765⟩,⟨(R u104 Z1849 104),(R Z5850 u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2818 126),(R Z7074 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3873⟩,⟨⟨Z1082,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z6168 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),(R Z7596 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4781 u76 76)⟩⟩,⟨⟨⟨Z269,Z4933,Z269,Z269⟩,⟨(R u90 Z1424 90),(R Z5636 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2362 62),(R Z6620 u111 111),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨(R Z570 u28 28),Z5045,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1731,Z5758,Z1731,Z1731⟩,⟨(R u116 Z2694 116),(R Z6895 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3733⟩,⟨⟨(R u1 Z823 1),(R (R Z5284 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5890,Z1879,Z1879⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7217 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z1118,(R Z5515 u93 93),Z1118,Z1118⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,⟨(R u62 Z3181 62),(R Z7696 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4830 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4857 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1195 20),(R (R Z5561 u93 93) u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2243,Z6352,Z2243,Z2243⟩,Z3321⟩,⟨⟨(R u7 Z335 7),(R Z4976 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5672 u109 109),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6753,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3577⟩,⟨⟨Z663,(R Z5222 u93 93),Z663,Z663⟩,⟨Z1761,(R (R Z5787 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2744,Z6942,Z2744,Z2744⟩,Z3787⟩,⟨⟨(R u90 Z910 90),(R (R Z5311 u63 63) u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 Z1952 104),(R Z6032 u74 74),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2946 57),Z7440,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4876 u76 76) u109 109) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),Z5593,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6436,Z2259,Z2259⟩,Z3382⟩,⟨⟨(R Z436 u74 74),Z4993,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1654 u94 94),Z5708,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2560,(R Z6829 u28 28),Z2560,Z2560⟩,Z3632⟩,⟨⟨(R u7 Z707 7),Z5241,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u67 67),(R Z5828 u109 109),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u62 Z2789 62),(R Z7035 u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩,⟨⟨Z1023,(R Z5457 u112 112),Z1023,Z1023⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u112 112),Z6100,(R (R u104 (R Z2077 u103 103) 104) u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1370,Z5613,Z1370,Z1370⟩,⟨Z2299,Z6508,Z2299,Z2299⟩,Z3439⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5019,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),Z5739,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z6880,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3675⟩,⟨⟨Z775,Z5263,Z775,Z775⟩,⟨Z1853,Z5857,Z1853,Z1853⟩,⟨Z2831,(R Z7098 u74 74),Z2831,Z2831⟩,Z3877⟩,⟨⟨Z1090,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1090,Z1090⟩,⟨Z2141,Z6184,Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),Z7608,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4952 u93 93),Z290,Z290⟩,⟨Z1461,(R (R Z5642 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z6660,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3510⟩,⟨⟨Z602,Z5051,Z602,Z602⟩,⟨Z1740,(R Z5768 u112 112),Z1740,Z1740⟩,⟨(R u116 Z2700 116),Z6903,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3754⟩,⟨⟨(R u65 Z845 65),(R Z5292 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z5964,Z1894,Z1894⟩,⟨(R u116 Z2911 116),Z7244,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z1127 u94 94),(R Z5519 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z6268,Z2207,Z2207⟩,⟨(R u62 Z3192 62),Z7708,(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4835 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4862 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1201 20),(R (R Z5568 u93 93) u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2247,Z6368,Z2247,Z2247⟩,Z3333⟩,⟨⟨(R u7 Z340 7),Z4980,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1614,(R Z5683 u109 109),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6764,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩,⟨⟨Z675,(R (R Z5228 u93 93) u112 112),Z675,Z675⟩,⟨Z1765,(R Z5796 u112 112),Z1765,Z1765⟩,⟨Z2767,Z6971,Z2767,Z2767⟩,Z3806⟩,⟨⟨(R Z943 u23 23),(R (R Z5423 u93 93) u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 Z1962 104),Z6051,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2955 121),(R Z7449 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4884 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5598,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2264,(R Z6456 u28 28),Z2264,Z2264⟩,Z3388⟩,⟨⟨(R Z464 u26 26),Z5002,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨(R Z2584 u52 52),(R Z6841 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2803 126),(R (R Z7043 u28 28) u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3859⟩,⟨⟨(R Z1046 u23 23),Z5468,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112),(R Z6112 u74 74),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4924,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1375,(R Z5618 u112 112),Z1375,Z1375⟩,⟨Z2318,Z6532,Z2318,Z2318⟩,Z3451⟩,⟨⟨Z550,(R Z5032 u109 109),Z550,Z550⟩,⟨Z1713,(R (R Z5746 u63 63) u127 127),Z1713,Z1713⟩,⟨(R u116 Z2646 116),(R Z6887 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3710⟩,⟨⟨Z780,(R (R Z5267 u63 63) u127 127),Z780,Z780⟩,⟨(R u116 Z1858 116),(R (R Z5862 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z7124 u74 74),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,(R Z3973 u76 76)⟩,⟨⟨Z1100,(R (R Z5505 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2162,Z6200,Z2162,Z2162⟩,⟨(R u116 Z3115 116),Z7639,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R (R Z4819 u76 76) u93 93) u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4961,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1472,Z5650,Z1472,Z1472⟩,⟨Z2402,(R Z6713 u74 74),Z2402,Z2402⟩,Z3522⟩,⟨⟨Z621,(R Z5208 u93 93),Z621,Z621⟩,⟨Z1746,(R Z5772 u112 112),Z1746,Z1746⟩,⟨(R u116 Z2709 116),Z6919,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3759⟩,⟨⟨(R u65 Z854 65),(R Z5296 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5980,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u104 Z2920 104),Z7300,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5532 u93 93),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2219,Z6296,Z2219,Z2219⟩,⟨(R u126 Z3197 126),(R Z7740 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4840 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4866 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1217 87),(R Z5577 u93 93),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2251,Z6408,Z2251,Z2251⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z4984 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6796 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨Z682,(R Z5232 u93 93),Z682,Z682⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨Z2772,Z6976,Z2772,Z2772⟩,Z3824⟩,⟨⟨(R u20 Z971 20),Z5431,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1975,Z6059,Z1975,Z1975⟩,⟨(R u121 Z2959 121),Z7470,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1352,Z5603,Z1352,Z1352⟩,⟨Z2276,Z6472,Z2276,Z2276⟩,Z3415⟩,⟨⟨Z499,Z5008,Z499,Z499⟩,⟨(R u1 Z1675 1),(R (R Z5725 u109 109) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,(R Z6847 u28 28),Z2596,Z2596⟩,Z3656⟩,⟨⟨(R u7 Z723 7),Z5252,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5843 u112 112),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z2812 126),(R Z7061 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3863⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5474 u112 112),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u57 Z2095 57),(R Z6128 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4929 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1390,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z6576,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3458⟩,⟨⟨Z557,(R Z5038 u112 112),Z557,Z557⟩,⟨Z1725,(R (R Z5751 u63 63) u127 127),Z1725,Z1725⟩,⟨Z2655,(R (R Z6891 u28 28) u74 74),Z2655,Z2655⟩,Z3716⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),Z5274,(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R u104 Z1862 104),(R (R Z5868 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u87 Z2864 87),(R (R Z7142 u74 74) u111 111),(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z4195⟩,⟨⟨Z1105,(R Z5510 u93 93),Z1105,Z1105⟩,⟨(R (R Z2185 u74 74) u122 122),Z6236,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7689 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4967 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u62 Z1515 62),(R Z5656 u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2408,(R Z6731 u74 74),Z2408,Z2408⟩,Z3530⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5212,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1753,Z5777,Z1753,Z1753⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6924,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3763⟩,⟨⟨(R u20 Z868 20),Z5301,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z5996,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2935 57),(R Z7367 u111 111),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5543 u93 93) u109 109),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2230,Z6307,Z2230,Z2230⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7772,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R Z4845 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4852 u76 76) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1182,Z1182⟩,⟨(R Z2240 u111 111),Z6336,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3318⟩,⟨⟨(R u7 Z310 7),(R Z4973 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1556,Z5668,Z1556,Z1556⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6739 u74 74),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3572⟩,⟨⟨Z655,Z5218,Z655,Z655⟩,⟨Z1758,Z5783,Z1758,Z1758⟩,⟨Z2735,Z6931,Z2735,Z2735⟩,Z3782⟩,⟨⟨(R u90 Z907 90),Z5307,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1948 u40 40),Z6016,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2942 57),Z7430,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4873 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5588,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2256,Z6420,Z2256,Z2256⟩,Z3373⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1651,(R (R Z5704 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u121 Z2550 121),(R Z6819 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩,⟨⟨(R Z702 u94 94),Z5237,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1805,(R (R Z5816 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u62 Z2783 62),(R Z7019 u111 111),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3829⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5453 u63 63) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6079,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7512 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4898 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1365 u28 28),Z5608,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2292 u76 76),(R Z6495 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3428⟩,⟨⟨Z535,(R Z5014 u112 112),Z535,Z535⟩,⟨(R u65 Z1698 65),(R Z5736 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6859,Z2632,Z2632⟩,Z3671⟩,⟨⟨Z770,(R Z5260 u109 109),Z770,Z770⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R (R Z5851 u63 63) u112 112) u127 127),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2825,(R Z7075 u74 74),Z2825,Z2825⟩,Z3874⟩,⟨⟨Z1084,(R Z5488 u112 112),Z1084,Z1084⟩,⟨(R u121 Z2125 121),Z6172,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7597,Z3071,Z3071⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z270,Z4934,Z270,Z270⟩,⟨(R u90 Z1433 90),(R (R (R Z5637 u63 63) u112 112) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2364 62),Z6632,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R Z571 u28 28),(R (R Z5046 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨(R u116 Z2695 116),(R Z6897 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3735⟩,⟨⟨(R u1 Z827 1),(R Z5287 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1883,Z5930,Z1883,Z1883⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z7223,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,Z4327⟩,⟨⟨Z1121,(R Z5516 u93 93),Z1121,Z1121⟩,⟨Z2194,(R Z6256 u28 28),Z2194,Z2194⟩,⟨(R u62 Z3182 62),Z7697,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4831 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1197,(R (R Z5562 u93 93) u109 109),Z1197,Z1197⟩,⟨Z2244,Z6356,Z2244,Z2244⟩,Z3322⟩,⟨⟨(R u7 Z336 7),(R Z4977 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1584 87),(R Z5673 u112 112),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6754 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3579⟩,⟨⟨Z665,(R Z5224 u93 93),Z665,Z665⟩,⟨Z1762,(R (R Z5788 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2755,Z6955,Z2755,Z2755⟩,Z3789⟩,⟨⟨(R Z913 u84 84),(R (R Z5312 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1954 104),Z6040,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),(R Z7444 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4879 u76 76) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),Z5594,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,(R Z6440 u111 111),Z2260,Z2260⟩,Z3384⟩,⟨⟨Z453,(R Z4995 u112 112),Z453,Z453⟩,⟨(R Z1655 u94 94),(R Z5709 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2566,Z6835,Z2566,Z2566⟩,Z3633⟩,⟨⟨(R u7 Z710 7),Z5242,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u62 Z2790 62),(R Z7038 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩,⟨⟨Z1030,(R (R Z5463 u63 63) u127 127),Z1030,Z1030⟩,⟨(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112),(R Z6104 u74 74),(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112)⟩,⟨(R u57 Z3020 57),(R Z7536 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1372,Z5614,Z1372,Z1372⟩,⟨Z2308,Z6512,Z2308,Z2308⟩,Z3443⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z5020 u63 63) u127 127),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1704 65),Z5740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),(R Z6884 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3677⟩,⟨⟨Z776,Z5264,Z776,Z776⟩,⟨(R u104 Z1855 104),(R (R Z5859 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2848 u23 23),(R Z7103 u74 74),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3878⟩,⟨⟨Z1097,Z5495,Z1097,Z1097⟩,⟨Z2151,Z6188,Z2151,Z2151⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7614,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z291,Z4955,Z291,Z291⟩,⟨Z1469,Z5644,Z1469,Z1469⟩,⟨(R u126 Z2391 126),(R Z6664 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨Z605,(R (R Z5053 u63 63) u127 127),Z605,Z605⟩,⟨Z1741,(R Z5769 u112 112),Z1741,Z1741⟩,⟨(R u116 Z2703 116),Z6905,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3756⟩,⟨⟨(R u65 Z847 65),(R Z5293 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z5968,Z1895,Z1895⟩,⟨(R u104 Z2912 104),(R Z7248 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R u62 Z3193 62),Z7714,(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4863 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1202,(R (R Z5569 u93 93) u112 112),Z1202,Z1202⟩,⟨Z2248,Z6380,Z2248,Z2248⟩,Z3335⟩,⟨⟨(R u7 Z342 7),Z4981,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5685 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6783 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨Z676,(R Z5229 u93 93),Z676,Z676⟩,⟨Z1771,(R Z5799 u112 112),Z1771,Z1771⟩,⟨Z2769,(R Z6972 u28 28),Z2769,Z2769⟩,Z3808⟩,⟨⟨(R u87 Z956 87),(R Z5426 u93 93),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u104 Z1963 104),Z6052,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2956 121),Z7457,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4885 u76 76) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5599,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2266,Z6460,Z2266,Z2266⟩,Z3390⟩,⟨⟨(R Z466 u26 26),(R Z5005 u112 112),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u1 Z1663 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z6842 u28 28),Z2585,Z2585⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R (R Z5246 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5839 u112 112),Z1822,Z1822⟩,⟨(R u126 Z2806 126),(R Z7044 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3860⟩,⟨⟨(R Z1049 u23 23),Z5470,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2083,(R Z6116 u74 74),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z7584,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4926,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1376,(R (R Z5624 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2320,(R Z6533 u28 28),Z2320,Z2320⟩,Z3452⟩,⟨⟨Z551,(R (R (R Z5035 u63 63) u109 109) u127 127),Z551,Z551⟩,⟨Z1718,Z5747,Z1718,Z1718⟩,⟨(R u116 Z2647 116),(R Z6888 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3712⟩,⟨⟨Z782,(R Z5270 u112 112),Z782,Z782⟩,⟨Z1859,Z5863,Z1859,Z1859⟩,⟨Z2852,(R (R Z7128 u28 28) u74 74),Z2852,Z2852⟩,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩,⟨⟨Z1101,(R (R Z5507 u63 63) u127 127),Z1101,Z1101⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,⟨(R u116 Z3117 116),Z7654,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4963,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u62 Z1504 62),(R (R Z5651 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2403,Z6715,Z2403,Z2403⟩,Z3524⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5209,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1749,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1749,Z1749⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6920,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3760⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5984,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u116 (R u104 Z2921 104) 116),Z7303,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5536 u93 93),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2223,Z6300,Z2223,Z2223⟩,⟨(R u126 Z3198 126),(R Z7750 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4841 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1223,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1223,Z1223⟩,⟨Z2252,(R Z6409 u28 28),Z2252,Z2252⟩,Z3352⟩,⟨⟨(R u1 Z396 1),Z4985,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1638,Z5694,Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z6802,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨Z687,(R Z5233 u93 93),Z687,Z687⟩,⟨Z1790,(R (R Z5806 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u62 Z2774 62),Z6978,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3825⟩,⟨⟨(R u20 Z973 20),Z5433,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z6060,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z7483 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5604,Z1358,Z1358⟩,⟨Z2282,Z6480,Z2282,Z2282⟩,Z3422⟩,⟨⟨Z503,Z5009,Z503,Z503⟩,⟨(R u65 Z1689 65),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2599 116),Z6848,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3661⟩,⟨⟨(R u7 Z725 7),Z5254,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R (R Z5846 u63 63) u112 112) u127 127),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z2813 126),(R Z7064 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩,⟨⟨Z1076,Z5475,Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R (R Z6132 u28 28) u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7591 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4776 u76 76) u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4930 u112 112),Z247,Z247⟩,⟨Z1391,(R Z5632 u112 112),Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z6580,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3469⟩,⟨⟨Z559,(R Z5039 u112 112),Z559,Z559⟩,⟨Z1726,(R (R Z5752 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2659,(R Z6892 u74 74),Z2659,Z2659⟩,Z3719⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),Z5275,(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5870 u63 63) u127 127),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7154 u74 74),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4197 u93 93)⟩,⟨⟨Z1108,(R Z5511 u93 93),Z1108,Z1108⟩,⟨(R (R Z2186 u74 74) u122 122),Z6240,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4968 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u62 Z1516 62),Z5658,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2425 u63 63),(R Z6732 u74 74),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3531⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z5213,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1754,(R (R Z5778 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6925,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3775⟩,⟨⟨(R u20 Z877 20),(R (R Z5302 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R Z7413 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5544 u93 93) u112 112),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2236 u111 111),Z6308,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z3301 126),Z7778,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4847 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4853 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1193 20),(R (R Z5552 u93 93) u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2241 u111 111),(R Z6340 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3319⟩,⟨⟨(R u7 Z315 7),(R Z4974 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1577 u23 23) u63 63),Z5670,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2477 u64 64),(R Z6744 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3574⟩,⟨⟨Z657,Z5219,Z657,Z657⟩,⟨Z1759,(R (R Z5785 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2740,Z6938,Z2740,Z2740⟩,Z3783⟩,⟨⟨(R u90 Z908 90),(R (R Z5309 u63 63) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1950 u40 40),(R Z6020 u111 111),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2943 57),(R Z7431 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4874 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5589,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2257,Z6424,Z2257,Z2257⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R (R Z4990 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1652,(R (R Z5706 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u121 Z2551 121),Z6823,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5238,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u62 Z2786 62),(R Z7024 u111 111),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3830⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5454,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7518,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4900 u63 63) u76 76) u127 127),Z163,Z163⟩,⟨Z1368,(R Z5610 u112 112),Z1368,Z1368⟩,⟨(R (R Z2293 u76 76) u112 112),Z6500,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3430⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5016,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z6865,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3672⟩,⟨⟨Z771,(R Z5261 u112 112),Z771,Z771⟩,⟨(R u104 Z1851 104),(R (R (R Z5852 u63 63) u112 112) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2826,(R Z7078 u74 74),Z2826,Z2826⟩,Z3875⟩,⟨⟨Z1087,(R Z5489 u112 112),Z1087,Z1087⟩,⟨(R Z2131 u109 109),Z6176,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7601,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z271,Z4935,Z271,Z271⟩,⟨(R (R Z1445 u76 76) u84 84),Z5638,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2365 62),(R Z6644 u111 111),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R Z572 u28 28),Z5047,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1735,(R (R Z5760 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u116 Z2697 116),(R (R Z6898 u74 74) u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3737⟩,⟨⟨(R u65 Z840 65),(R Z5288 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨(R u116 Z2909 116),Z7232,(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4359⟩,⟨⟨(R Z1124 u94 94),(R Z5517 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,Z6260,Z2196,Z2196⟩,⟨(R u62 Z3183 62),(R Z7702 u111 111),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4859 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1199 20),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2245,Z6360,Z2245,Z2245⟩,Z3324⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5678,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2507,Z6755,Z2507,Z2507⟩,Z3589⟩,⟨⟨Z666,(R Z5225 u93 93),Z666,Z666⟩,⟨Z1763,(R (R Z5789 u109 109) u112 112),Z1763,Z1763⟩,⟨Z2764,(R Z6961 u28 28),Z2764,Z2764⟩,Z3803⟩,⟨⟨Z917,(R Z5418 u93 93),Z917,Z917⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R Z7445 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1316 90),Z5596,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2261,Z6448,Z2261,Z2261⟩,Z3385⟩,⟨⟨(R Z461 u26 26),Z5000,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1656 u94 94),(R Z5710 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2581 u52 52),(R Z6839 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3635⟩,⟨⟨(R u7 Z713 7),Z5243,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R (R Z5834 u63 63) u109 109) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u62 Z2792 62),(R Z7040 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3854⟩,⟨⟨Z1032,(R Z5466 u112 112),Z1032,Z1032⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),(R Z6108 u74 74),(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨(R u57 Z3021 57),(R Z7568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4922,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1373,Z5615,Z1373,Z1373⟩,⟨Z2310,Z6520,Z2310,Z2310⟩,Z3445⟩,⟨⟨Z547,(R Z5022 u112 112),Z547,Z547⟩,⟨Z1706,Z5741,Z1706,Z1706⟩,⟨(R u116 Z2643 116),(R Z6885 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3707⟩,⟨⟨Z777,Z5265,Z777,Z777⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5860,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R (R Z2849 u23 23) u63 63),(R Z7112 u74 74),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,Z3879⟩,⟨⟨Z1098,(R (R Z5498 u63 63) u127 127),Z1098,Z1098⟩,⟨Z2157,Z6192,Z2157,Z2157⟩,⟨(R u116 Z3106 116),(R Z7633 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨Z292,Z4957,Z292,Z292⟩,⟨Z1470,(R (R Z5646 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u126 Z2393 126),Z6672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3515⟩,⟨⟨Z609,(R (R Z5055 u63 63) u127 127),Z609,Z609⟩,⟨Z1743,(R Z5770 u112 112),Z1743,Z1743⟩,⟨(R u116 Z2704 116),Z6911,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3757⟩,⟨⟨(R u65 Z851 65),(R Z5294 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5972,Z1897,Z1897⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7253 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5525 u93 93) u112 112),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2213,(R Z6284 u111 111),Z2213,Z2213⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7734 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4864 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1206 u23 23),(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2249,Z6400,Z2249,Z2249⟩,Z3337⟩,⟨⟨Z387,Z4982,Z387,Z387⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6784,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3606⟩,⟨⟨Z677,(R Z5230 u93 93),Z677,Z677⟩,⟨Z1773,(R Z5800 u112 112),Z1773,Z1773⟩,⟨Z2770,Z6973,Z2770,Z2770⟩,Z3818⟩,⟨⟨Z958,(R Z5427 u93 93),Z958,Z958⟩,⟨(R u104 Z1965 104),Z6055,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2957 121),(R Z7458 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4886 u76 76) u112 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5601 u112 112),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2270,Z6464,Z2270,Z2270⟩,Z3412⟩,⟨⟨Z493,Z5006,Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5718 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u52 52),(R Z6844 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3647⟩,⟨⟨(R u7 Z720 7),Z5248,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5841 u112 112),Z1827,Z1827⟩,⟨(R u126 Z2807 126),(R Z7049 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩,⟨⟨(R u87 Z1053 87),(R (R Z5472 u63 63) u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u57 Z2086 57),(R Z6120 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z7588 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4927,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1377,(R (R Z5625 u109 109) u112 112),Z1377,Z1377⟩,⟨Z2348,(R Z6536 u28 28),Z2348,Z2348⟩,Z3454⟩,⟨⟨Z553,(R Z5036 u112 112),Z553,Z553⟩,⟨Z1723,(R (R Z5749 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u116 Z2648 116),(R Z6889 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3713⟩,⟨⟨Z783,Z5271,Z783,Z783⟩,⟨(R u116 Z1860 116),(R (R Z5865 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u87 Z2855 87),(R (R Z7133 u28 28) u74 74),(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z1102,(R (R Z5508 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2173,(R Z6224 u111 111),Z2173,Z2173⟩,⟨(R Z3120 u122 122),Z7674,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4965 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u62 Z1509 62),(R (R Z5652 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2405,Z6716,Z2405,Z2405⟩,Z3525⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5210,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1750,Z5774,Z1750,Z1750⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6922 u28 28),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3761⟩,⟨⟨Z859,Z5299,Z859,Z859⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z5988,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7322 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5538 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2224,Z6304,Z2224,Z2224⟩,⟨(R u126 Z3202 126),(R Z7765 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4842 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4868 u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2253,(R Z6411 u28 28),Z2253,Z2253⟩,Z3353⟩,⟨⟨(R u1 Z398 1),Z4986,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1642,(R (R Z5697 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u121 Z2544 121),(R Z6808 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨Z693,(R (R (R Z5234 u63 63) u93 93) u127 127),Z693,Z693⟩,⟨Z1791,(R (R Z5810 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u62 Z2777 62),(R Z6979 u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3826⟩,⟨⟨(R u20 Z976 20),Z5440,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1359,Z5605,Z1359,Z1359⟩,⟨(R Z2289 u112 112),(R Z6484 u111 111),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3424⟩,⟨⟨Z514,Z5010,Z514,Z514⟩,⟨(R u65 Z1692 65),(R Z5732 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z6849,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3663⟩,⟨⟨Z758,Z5255,Z758,Z758⟩,⟨(R u104 Z1845 104),(R Z5847 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2815 126),(R (R Z7072 u28 28) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3866⟩,⟨⟨Z1077,Z5476,Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z6136 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4777 u76 76) u112 112)⟩⟩,⟨⟨⟨Z267,Z4931,Z267,Z267⟩,⟨Z1393,(R Z5633 u112 112),Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R Z6592 u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3470⟩,⟨⟨Z561,(R (R (R Z5041 u63 63) u112 112) u127 127),Z561,Z561⟩,⟨Z1729,(R Z5754 u112 112),Z1729,Z1729⟩,⟨Z2665,(R Z6893 u74 74),Z2665,Z2665⟩,Z3725⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5276 u63 63) u127 127),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u116 Z1864 116),(R (R Z5871 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2878,(R Z7192 u28 28),Z2878,Z2878⟩,(R Z4199 u93 93)⟩,⟨⟨Z1112,(R (R Z5513 u93 93) u109 109),Z1112,Z1112⟩,⟨(R (R Z2187 u74 74) u122 122),Z6244,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4969 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1520 62),(R (R Z5662 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2427 u63 63),(R Z6733 u74 74),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3534⟩,⟨⟨Z652,(R Z5215 u112 112),Z652,Z652⟩,⟨Z1755,Z5779,Z1755,Z1755⟩,⟨Z2719,Z6926,Z2719,Z2719⟩,Z3776⟩,⟨⟨(R u90 Z895 90),Z5303,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z7419,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5546 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2237 u111 111),Z6316,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3303 126),(R Z7791 u111 111),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4856 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1194 20),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,Z3320⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4975 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1578 u23 23) u63 63),(R (R Z5671 u63 63) u127 127),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6749,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3575⟩,⟨⟨Z660,(R (R Z5221 u63 63) u127 127),Z660,Z660⟩,⟨Z1760,Z5786,Z1760,Z1760⟩,⟨Z2741,Z6939,Z2741,Z2741⟩,Z3784⟩,⟨⟨Z909,Z5310,Z909,Z909⟩,⟨(R u104 Z1951 104),Z6028,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),(R Z7434 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5591 u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2258,Z6428,Z2258,Z2258⟩,Z3378⟩,⟨⟨(R u65 Z431 65),Z4992,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1653 u94 94),(R (R Z5707 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2556,Z6825,Z2556,Z2556⟩,Z3620⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5240 u112 112),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2787 62),Z7026,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3832⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5456 u109 109),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 Z2068 104),(R Z6092 u111 111),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4901 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1369,Z5612,Z1369,Z1369⟩,⟨(R (R Z2294 u76 76) u112 112),Z6504,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3437⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5018,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1701 65),Z5738,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z6870,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3674⟩,⟨⟨Z774,Z5262,Z774,Z774⟩,⟨(R u116 Z1852 116),(R (R Z5856 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2828,(R (R Z7097 u28 28) u74 74),Z2828,Z2828⟩,Z3876⟩,⟨⟨Z1088,(R Z5491 u112 112),Z1088,Z1088⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7602 u111 111),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨Z272,(R (R Z4936 u63 63) u127 127),Z272,Z272⟩,⟨Z1450,Z5641,Z1450,Z1450⟩,⟨(R u62 Z2367 62),Z6652,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3509⟩,⟨⟨Z599,(R (R Z5050 u63 63) u127 127),Z599,Z599⟩,⟨Z1739,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1739,Z1739⟩,⟨(R u116 Z2698 116),(R Z6900 u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3738⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z5960 u74 74),Z1893,Z1893⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7238 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z5518 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨(R u62 Z3191 62),Z7705,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4861 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1200 20),(R (R Z5566 u93 93) u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2246,(R Z6364 u28 28),Z2246,Z2246⟩,Z3326⟩,⟨⟨(R u7 Z339 7),Z4979,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,(R (R Z5679 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨Z669,(R (R Z5227 u93 93) u109 109),Z669,Z669⟩,⟨Z1764,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1764,Z1764⟩,⟨Z2766,(R Z6968 u111 111),Z2766,Z2766⟩,Z3805⟩,⟨⟨(R u20 Z926 20),(R Z5421 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1961 104),Z6048,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2954 121),(R Z7446 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4883 u76 76) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5597 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2262,Z6452,Z2262,Z2262⟩,Z3386⟩,⟨⟨Z462,(R (R Z5001 u63 63) u127 127),Z462,Z462⟩,⟨(R Z1658 u94 94),Z5712,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2582 u52 52),(R Z6840 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3642⟩,⟨⟨(R u7 Z714 7),Z5244,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1818,Z1818⟩,⟨(R u126 Z2800 126),(R Z7042 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3858⟩,⟨⟨(R Z1044 u23 23),Z5467,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112),(R Z6111 u74 74),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112)⟩,⟨(R u57 Z3022 57),Z7572,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4923 u93 93),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1374,(R (R Z5616 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2316,(R Z6524 u111 111),Z2316,Z2316⟩,Z3446⟩,⟨⟨Z548,(R (R Z5028 u63 63) u127 127),Z548,Z548⟩,⟨Z1712,(R (R Z5742 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u116 Z2645 116),(R Z6886 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3708⟩,⟨⟨Z779,Z5266,Z779,Z779⟩,⟨(R u104 Z1857 104),(R (R Z5861 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2850 u23 23) u63 63),(R (R Z7118 u28 28) u74 74),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,Z3881⟩,⟨⟨Z1099,(R (R Z5502 u63 63) u127 127),Z1099,Z1099⟩,⟨Z2159,(R Z6196 u28 28),Z2159,Z2159⟩,⟨(R u116 Z3114 116),Z7637,(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨Z293,(R Z4959 u112 112),Z293,Z293⟩,⟨Z1471,(R (R Z5649 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u126 Z2394 126),(R Z6708 u111 111),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩,⟨⟨Z620,(R (R Z5056 u63 63) u127 127),Z620,Z620⟩,⟨Z1744,(R Z5771 u112 112),Z1744,Z1744⟩,⟨(R u116 Z2706 116),Z6917,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3758⟩,⟨⟨(R u65 Z853 65),(R Z5295 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5976,Z1903,Z1903⟩,⟨(R u116 Z2917 116),Z7299,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2217,Z6292,Z2217,Z2217⟩,⟨(R u126 Z3195 126),(R Z7737 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4865 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1212 87),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2250,Z6404,Z2250,Z2250⟩,Z3339⟩,⟨⟨(R u1 Z389 1),(R Z4983 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5691 u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z6789,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨Z680,(R Z5231 u93 93),Z680,Z680⟩,⟨Z1787,(R (R (R Z5801 u63 63) u112 112) u127 127),Z1787,Z1787⟩,⟨Z2771,Z6975,Z2771,Z2771⟩,Z3823⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 Z1966 104),Z6056,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),Z7464,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4887 u76 76) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,Z5602,Z1341,Z1341⟩,⟨Z2271,Z6468,Z2271,Z2271⟩,Z3413⟩,⟨⟨Z496,Z5007,Z496,Z496⟩,⟨(R u1 Z1672 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2590 116),(R (R Z6845 u28 28) u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R Z5251 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z7060 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3862⟩,⟨⟨Z1056,(R Z5473 u109 109),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R Z6124 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z7589 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4928,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,(R Z5628 u109 109),Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z6572,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨Z555,(R Z5037 u112 112),Z555,Z555⟩,⟨Z1724,Z5750,Z1724,Z1724⟩,⟨(R u116 Z2649 116),(R Z6890 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3715⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5273,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R (R Z5867 u63 63) u127 127),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u87 Z2858 87),(R Z7141 u74 74),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z1103,(R Z5509 u93 93),Z1103,Z1103⟩,⟨(R Z2183 u122 122),Z6232,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3124,(R Z7688 u28 28),Z3124,Z3124⟩,(R (R Z4822 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4966 u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u62 Z1510 62),Z5653,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2406,Z6727,Z2406,Z2406⟩,Z3528⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),Z5211,(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1752,Z5775,Z1752,Z1752⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6923,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3762⟩,⟨⟨Z864,Z5300,Z864,Z864⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5992 u28 28),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u104 Z2924 104),Z7364,(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4603⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2225,Z6305,Z2225,Z2225⟩,⟨(R u126 Z3207 126),Z7769,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4869 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1235,Z1235⟩,⟨Z2254,(R Z6412 u28 28),Z2254,Z2254⟩,Z3359⟩,⟨⟨(R u65 Z424 65),Z4987,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1649,(R (R Z5701 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6809,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5235,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1793,(R (R Z5813 u63 63) u127 127),Z1793,Z1793⟩,⟨(R u62 Z2780 62),Z6988,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3827⟩,⟨⟨(R u20 Z982 20),(R (R Z5442 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),Z6076,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7497,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4743 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4895 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1363 u28 28),Z5606,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6492,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3425⟩,⟨⟨Z515,(R (R Z5011 u63 63) u127 127),Z515,Z515⟩,⟨(R u65 Z1694 65),(R Z5734 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u122 122),Z6852,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3665⟩,⟨⟨Z764,(R (R Z5257 u63 63) u127 127),Z764,Z764⟩,⟨(R u116 Z1847 116),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2816 126),(R Z7073 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩,⟨⟨Z1079,(R (R Z5480 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z6148 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R (R Z7594 u28 28) u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z268,Z4932,Z268,Z268⟩,⟨(R u90 Z1421 90),(R Z5635 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2360 62),Z6600,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨Z564,Z5043,Z564,Z564⟩,⟨Z1730,Z5755,Z1730,Z1730⟩,⟨(R u116 Z2693 116),(R Z6894 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3729⟩,⟨⟨Z811,(R Z5278 u112 112),Z811,Z811⟩,⟨Z1871,(R (R Z5872 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z7198,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z1114,(R (R Z5514 u93 93) u112 112),Z1114,Z1114⟩,⟨(R (R Z2188 u74 74) u122 122),Z6248,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4971 u93 93) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨Z2458,(R Z6737 u74 74),Z2458,Z2458⟩,Z3545⟩,⟨⟨Z653,Z5216,Z653,Z653⟩,⟨Z1756,Z5780,Z1756,Z1756⟩,⟨Z2723,Z6928,Z2723,Z2723⟩,Z3778⟩,⟨⟨Z897,Z5304,Z897,Z897⟩,⟨Z1943,Z6008,Z1943,Z1943⟩,⟨(R u57 Z2940 57),Z7425,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4671 u63 63) u112 112) u127 127)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5547 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2238 u111 111),Z6328,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u126 Z3305 126),(R Z4849 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27716 ok27716)
