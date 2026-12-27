import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s13887 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 891803991590617126) (lf 155653) (lf 155653)) (lf 981897982089117834) (lf 3514795) (lf 125351036977206)) (node (lf 11879456909) (lf 53332287348821) (lf 3457383) (lf 126451891093588)) (node (lf 102816082665643) (lf 107598678076773038304280612) (lf 123154362794048) (lf 138001461411888)) (node (lf 105015844126878) (lf 7449747505) (lf 123153356161052) (lf 1044931877552914440))) (node (node (node (lf 1105927) (lf 8191246178216592326704) (lf 1105927) (lf 1105927)) (lf 7449747535) (lf 3277079) (lf 1026938369496236086)) (node (lf 102265185853578) (lf 9224371956933029609626) (lf 3449251) (lf 137998104789004)) (node (lf 129754184654988) (lf 9076843046387410583718) (lf 1026943869403299936) (lf 138001863344196)) (node (lf 15369543875) (lf 2023651) (lf 1035930175722176552) (lf 122052099637256))) (node (node (node (lf 1269899) (lf 936856480538820676) (lf 1269899) (lf 1269899)) (lf 16040845519) (lf 3424567) (lf 102262635315258)) (node (lf 35736342732817) (lf 6376087583) (lf 3441023) (lf 138001997414422)) (node (lf 16040452263) (lf 15638249700) (lf 981879282806915100) (lf 76971719622664)) (node (lf 8486466157489704943750) (lf 7986798647) (lf 117655797940264) (lf 891809487940616214))) (node (node (lf 1433739) (lf 12544308438262711230546) (lf 3178833) (lf 126450951569472)) (node (lf 26940786663461) (lf 12986944728738332016672) (lf 9060220968) (lf 16845881380)) (node (lf 1396180759362289702) (lf 1941677) (lf 5637668892) (lf 108856349065224)) (node (lf 57729259970569) (lf 2105565) (lf 981879282807078956) (lf 107758045659168)))) (node (node (node (node (lf 548883) (lf 999890383050309670) (lf 548883) (lf 548883)) (lf 14832771269) (lf 3293449) (lf 109956800512054)) (node (lf 10256777031044682629126) (lf 66526426882121) (lf 3457387) (lf 1008926170412744794)) (node (lf 837765199679471754) (lf 129757741859012) (lf 9329000512) (lf 1130517867491098672)) (node (lf 1597507) (lf 1657385143260282928) (lf 126451891093532) (lf 936856480001851400))) (node (node (node (lf 581639) (lf 1044931877553242160) (lf 581639) (lf 581639)) (lf 6375989319) (lf 3178785) (lf 123153356161078)) (node (lf 18143888236557) (lf 6241869853) (lf 3187075) (lf 138001461116940)) (node (lf 7449485359) (lf 8121032807) (lf 125353386246244) (lf 138001997561926)) (node (lf 56630151028807) (lf 1859795) (lf 7114063912) (lf 76971719704588))) (node (node (node (lf 80999653353768227677749252) (lf 936857580050448454) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12396644407632502259728) (lf 3350935) (lf 109958276907072)) (node (lf 2617548835) (lf 123710025162959) (lf 117656804573195) (lf 137999044313114)) (node (lf 3288703017) (lf 61030076604459) (lf 4295409692) (lf 122052099096584)) (node (lf 40136939708425) (lf 1693419988264583256) (lf 1035951066443415592) (lf 909835981346619414))) (node (node (lf 1695879) (lf 1761367) (lf 3490133) (lf 109959216529480)) (node (lf 57727649128487) (lf 1153045214564942032) (lf 123154362794024) (lf 1130496976098770982)) (node (lf 137451705688234) (lf 909415) (lf 981894675969933340) (lf 765703198936973320)) (node (lf 57730333745161) (lf 25636552798) (lf 94566053740588) (lf 1044926379994693668)))) (node (node (node (node (lf 1597575) (lf 882798991359115306) (lf 1597575) (lf 1597575)) (lf 1062970472298791108) (lf 3244301) (lf 109959216431158)) (node (lf 32437539397651) (lf 66526963769417) (lf 3441009) (lf 1026943867457142880)) (node (lf 26941055131661) (lf 108203214782563847118798886) (lf 1026930675263766600) (lf 138001998397510)) (node (lf 5570617411) (lf 974947) (lf 94565113888808) (lf 936857579513495560))) (node (node (node (lf 9740205138888510980100) (lf 999907981678854214) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 14027448519) (lf 3162407) (lf 102262634971194)) (node (lf 6375612447) (lf 15101305051) (lf 3416479) (lf 137999044263958)) (node (lf 11879702699) (lf 7047258185) (lf 109955994943516) (lf 138002265997386)) (node (lf 98531217821735768226848774) (lf 958549) (lf 1035937872303685672) (lf 108856349032470))) (node (node (node (lf 647199) (lf 1044943972181147718) (lf 647199) (lf 647199)) (lf 1008921229322158224) (lf 3522881) (lf 8053751872)) (node (lf 11476983971) (lf 1008928926708908190) (lf 9060139036) (lf 138000118136864)) (node (lf 4362477585) (lf 893035) (lf 119852807667740) (lf 107756703186952)) (node (lf 57730333745223) (lf 893021) (lf 125352379449384) (lf 114355115524118))) (node (node (lf 7600842271574581133446) (lf 52232641372183) (lf 3408225) (lf 109959216709704)) (node (lf 57727112224777) (lf 7181492323) (lf 109960223064118) (lf 1130514568285077542)) (node (lf 4094124061) (lf 7449960527) (lf 7114227740) (lf 936839987327189000)) (node (lf 127557309112516) (lf 3187075) (lf 94566053920812) (lf 114355115524132)))) (node (node (node (node (lf 872488965) (lf 882802289893998640) (lf 872488965) (lf 872488965)) (lf 1695823) (lf 3293455) (lf 125351037141046)) (node (lf 50031738707987) (lf 12765561280206010400794) (lf 3252619) (lf 16845881352)) (node (lf 97318390292621) (lf 135805324288199) (lf 9060679764) (lf 138003609010270)) (node (lf 13624729795) (lf 811059) (lf 125351036895272) (lf 111056580591624))) (node (node (node (lf 221195) (lf 891820484265033796) (lf 221195) (lf 221195)) (lf 14966972619) (lf 3195179) (lf 8265123232001670463546)) (node (lf 12819095707) (lf 53332690034775) (lf 3539325) (lf 138000118136854)) (node (lf 11745452199) (lf 8121032777) (lf 7113867292) (lf 1130534362313244752)) (node (lf 7896134315035445444742) (lf 8121147447) (lf 126450682986536) (lf 792724797103849494))) (node (node (node (lf 1302673) (lf 1044949469739286608) (lf 1302673) (lf 1302673)) (lf 14698602707) (lf 3227975) (lf 123152416636992)) (node (lf 56628540153895) (lf 53332690018337) (lf 7113768967) (lf 138002265882656)) (node (lf 11879678096) (lf 892973) (lf 8053506076) (lf 91262015537160)) (node (lf 57729796874309) (lf 2105595) (lf 94563637575724) (lf 91262015537184))) (node (node (lf 3288473609) (lf 135254830145746) (lf 3391845) (lf 1026943867054456916)) (node (lf 90067113590792198824411146) (lf 15504007363) (lf 9060679734) (lf 1130512369530224682)) (node (lf 12819316910) (lf 131407076245678) (lf 119853881704476) (lf 891809487940616200)) (node (lf 12175328513094792527882) (lf 3318163) (lf 109955995140150) (lf 8560081975002093977638))))) (node (node (node (node (node (lf 286725) (lf 8191246172719034187814) (lf 286725) (lf 286725)) (lf 14027415749) (lf 3383707) (lf 126450682822710)) (node (lf 14027202705) (lf 48934106603593) (lf 3359083) (lf 8053932116)) (node (lf 102815948431523) (lf 107598678076773038304034852) (lf 125353386082368) (lf 1130511270421233712)) (node (lf 175926223011888) (lf 7315529777) (lf 125351439925276) (lf 12751405064))) (node (node (node (lf 73735) (lf 8560181059691454447664) (lf 73735) (lf 73735)) (lf 5302214727) (lf 3293463) (lf 119854821228598)) (node (lf 119857371897994) (lf 9224362949183415074970) (lf 3473785) (lf 137998104821772)) (node (lf 1433647) (lf 9076870068535266164902) (lf 1035951068658057312) (lf 1130534361507938372)) (node (lf 15369576645) (lf 2023635) (lf 109955995140136) (lf 127550328864776))) (node (node (node (lf 1400971) (lf 8560226106682844512324) (lf 1400971) (lf 1400971)) (lf 1712209) (lf 3359035) (lf 109956800512064)) (node (lf 53330676293661) (lf 6376054863) (lf 3473791) (lf 138002265882646)) (node (lf 16040583343) (lf 128108541542600) (lf 94565113888796) (lf 107756703105032)) (node (lf 1646665) (lf 16577781975) (lf 119853881704488) (lf 96762929217558))) (node (node (lf 1695883) (lf 12544308436063486623812) (lf 3211601) (lf 126451891093568)) (node (lf 22542605918217) (lf 123710025212113) (lf 109960223064104) (lf 138001997414436)) (node (lf 1414163272303001642) (lf 1957999) (lf 123151745286172) (lf 114354578292744)) (node (lf 57730333810761) (lf 140754267504860) (lf 94565114052652) (lf 108857557303328)))) (node (node (node (node (lf 548899) (lf 1044926379995103270) (lf 548899) (lf 548899)) (lf 15906513093) (lf 3326217) (lf 1008916274136809526)) (node (lf 84023517546408279781031942) (lf 53332287332425) (lf 3285391) (lf 1026940569861783642)) (node (lf 1417261) (lf 129757943210180) (lf 9060679744) (lf 1130531061630828592)) (node (lf 4765294659) (lf 1657384043480219696) (lf 8053932060) (lf 107758045659144))) (node (node (node (lf 1368199) (lf 891820491110137924) (lf 1368199) (lf 1368199)) (lf 7449731143) (lf 3211553) (lf 125351439925302)) (node (lf 1302559) (lf 6510321749) (lf 3219847) (lf 1130512367516958732)) (node (lf 3154468903) (lf 7047274569) (lf 126452897874022) (lf 1130525565549002822)) (node (lf 56630687899719) (lf 137455464104146) (lf 8053588008) (lf 7305793435686459179020))) (node (node (node (lf 9887580933094851559428) (lf 8191291226307494019142) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 15101206735) (lf 3408193) (lf 109959216431168)) (node (lf 2885984291) (lf 123710025162911) (lf 123154362793995) (lf 1130496975293464602)) (node (lf 4362477613) (lf 13355938164705535475786) (lf 109955995058204) (lf 2416181256)) (node (lf 48933703852103) (lf 1693419988130267224) (lf 123153356161064) (lf 936857579513495574))) (node (node (lf 1433759) (lf 52232775721031) (lf 3342681) (lf 963880278534307912)) (node (lf 57727112241161) (lf 140752589668560) (lf 126452897726504) (lf 1130500274633703462)) (node (lf 137451705688218) (lf 909391) (lf 109958276907036) (lf 792724797103849480)) (node (lf 114912455614661) (lf 25636487262) (lf 981879283881033772) (lf 1044931877552914468)))) (node (node (node (node (lf 1597579) (lf 891817191635730480) (lf 1597579) (lf 1597579)) (lf 1062970472298791052) (lf 3162383) (lf 117653516222518)) (node (lf 50029725442067) (lf 12691900407449987498056) (lf 3457393) (lf 1035953266674679908)) (node (lf 33538124898341) (lf 128108608643271) (lf 109960223457352) (lf 138002266832970)) (node (lf 6644359235) (lf 974931) (lf 94566053412904) (lf 108857557303304))) (node (node (node (lf 79791760605864921497911300) (lf 114361960693840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 14966989007) (lf 3227943) (lf 900822187169611834)) (node (lf 2080595991) (lf 1810651) (lf 3441021) (lf 16844587030)) (node (lf 11879702695) (lf 7047258153) (lf 5637472284) (lf 1130525565817438282)) (node (lf 98531217821735768159698950) (lf 991351) (lf 109959216431144) (lf 5905842198))) (node (node (node (lf 647215) (lf 1071965570348023878) (lf 647215) (lf 647215)) (lf 1728595) (lf 3547567) (lf 117654858416192)) (node (lf 124256223805603) (lf 1004422578034032798) (lf 9060384796) (lf 138000520839200)) (node (lf 11879694508) (lf 7315742821) (lf 123151745204252) (lf 108856349032456)) (node (lf 48933166964745) (lf 892989) (lf 126451891093544) (lf 122052099637270))) (node (node (lf 1140957193) (lf 122609976631495) (lf 3440993) (lf 117654858416212)) (node (lf 57727649128457) (lf 15504023779) (lf 9060384822) (lf 137999850078246)) (node (lf 4362575917) (lf 16040902862) (lf 8053751836) (lf 91265370996744)) (node (lf 1663051) (lf 3195139) (lf 102258876825654) (lf 122052099637284)))) (node (node (node (node (lf 2483101701) (lf 8560172052492199690288) (lf 2483101701) (lf 2483101701)) (lf 5436465227) (lf 3326223) (lf 126450682986550)) (node (lf 85231410240267290920763402) (lf 122610245066955) (lf 3375481) (lf 108859503460360)) (node (lf 129754184655018) (lf 131407143297191) (lf 1008923973335646294) (lf 138004280098920)) (node (lf 15235375299) (lf 679987) (lf 126450682740776) (lf 114355115524104))) (node (node (node (lf 352267) (lf 8191246189211708604484) (lf 352267) (lf 352267)) (lf 16040714443) (lf 3244331) (lf 981886980462428218)) (node (lf 14966579355) (lf 6510338139) (lf 3359103) (lf 138000520839190)) (node (lf 12819226795) (lf 8121032745) (lf 8053391388) (lf 1130534363252768862)) (node (lf 8486430125394151096454) (lf 974951) (lf 7114227752) (lf 891803990382395414))) (node (node (node (lf 1433745) (lf 1071971067906162768) (lf 1433745) (lf 1433745)) (lf 14430134467) (lf 3293511) (lf 123153356161088)) (node (lf 88858040197222780681601030) (lf 53332689952801) (lf 7113768971) (lf 138002668584992)) (node (lf 3959873587) (lf 7315693613) (lf 102261695397916) (lf 93461307228168)) (node (lf 44535120437257) (lf 2056429) (lf 1008900880973873196) (lf 96760244764704))) (node (node (lf 5435957257) (lf 135254360342726) (lf 3424613) (lf 123152416637012)) (node (lf 90068884478223274941366282) (lf 15504007331) (lf 109960223064128) (lf 1130514568553513002)) (node (lf 12819316894) (lf 131407076245678) (lf 119854821228572) (lf 936845484885409800)) (node (lf 12175328519692063694858) (lf 3350935) (lf 5637668918) (lf 7305793449980110340134))))) (node (node (node (node (node (lf 548869) (lf 8560181054193896308774) (lf 548869) (lf 548869)) (lf 15906513099) (lf 3178761) (lf 7114063926)) (node (lf 1812127763) (lf 66526426882133) (lf 3391851) (lf 981902373625217110)) (node (lf 783720904639398026) (lf 1062977070778040516) (lf 126452897726528) (lf 1130512369932877872)) (node (lf 175926223011872) (lf 1657385143260479568) (lf 125352379449372) (lf 891820483057057800))) (node (node (node (lf 188423) (lf 936845485422542896) (lf 188423) (lf 188423)) (lf 6375989323) (lf 3195163) (lf 1026943867054456886)) (node (lf 119859250946186) (lf 1810525) (lf 3506553) (lf 1130494775330652172)) (node (lf 3288719403) (lf 9076870067985174806694) (lf 123154362876000) (lf 1130514570432561222)) (node (lf 125357748953282) (lf 2056419) (lf 119852807749672) (lf 130849266401288))) (node (node (node (lf 1663115) (lf 999906875724726340) (lf 1663115) (lf 1663115)) (lf 5436465225) (lf 3391803) (lf 1008916274136809536)) (node (lf 10625756950164884652048) (lf 6376054815) (lf 3539327) (lf 138003608223766)) (node (lf 1450033) (lf 15638249672) (lf 94566053412892) (lf 108856348950536)) (node (lf 44535120453701) (lf 13872496543863466164312) (lf 119854821228584) (lf 891820483057057814))) (node (node (lf 1302663) (lf 12544308438262509879364) (lf 3391829) (lf 8053932096)) (node (lf 57727112241189) (lf 141302345490641) (lf 9060384808) (lf 138002265882660)) (node (lf 1414163272303001626) (lf 7449960551) (lf 7114063900) (lf 5905874952)) (node (lf 48933703852041) (lf 210014640652382) (lf 94566053576748) (lf 122052099637280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1071947978161979430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 14027366541) (lf 3178765) (lf 1026930672914726966)) (node (lf 1269787) (lf 66526963769429) (lf 3375473) (lf 1035947768177016922)) (node (lf 26941055131685) (lf 1892455) (lf 963880280480464968) (lf 1071953476190060592)) (node (lf 5033730115) (lf 974965) (lf 900814488306286632) (lf 999906875724562440))) (node (node (node (lf 1630343) (lf 936857586895552582) (lf 1630343) (lf 1630343)) (lf 7449862223) (lf 3244321) (lf 8053932086)) (node (lf 2214846491) (lf 6510321693) (lf 3375485) (lf 1130514566540247052)) (node (lf 7449468971) (lf 7047274537) (lf 8053932039) (lf 1130534361642156102)) (node (lf 98530627489893313900199942) (lf 991349) (lf 109956800512040) (lf 882782498684698636))) (node (node (node (lf 9887652990688889487364) (lf 8560226107782356140102) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 15101206729) (lf 3440961) (lf 123151745450048)) (node (lf 2886000675) (lf 1008928926708973774) (lf 9060679691) (lf 138001461231642)) (node (lf 4362477609) (lf 13355938164705535475754) (lf 5637586972) (lf 91262015504392)) (node (lf 57729796874311) (lf 2056411) (lf 1035953265466703912) (lf 108857557303318))) (node (node (lf 1695903) (lf 52232775720983) (lf 3391835) (lf 1026930673317609544)) (node (lf 26940786647049) (lf 140752589652176) (lf 9060679720) (lf 138001461329958)) (node (lf 137451504222362) (lf 909359) (lf 109959216431132) (lf 882796790993436680)) (node (lf 114362699792580) (lf 2105568) (lf 1026915280154820652) (lf 936857579513495588)))) (node (node (node (node (lf 1597603) (lf 104465416519728) (lf 1597603) (lf 1597603)) (lf 1062970471896088716) (lf 3211535) (lf 119852807913526)) (node (lf 50031738724379) (lf 1794139) (lf 3482023) (lf 125352379498596)) (node (lf 33538393350181) (lf 131407277777095) (lf 117656804573268) (lf 138002669486160)) (node (lf 13356277955) (lf 974899) (lf 5637586984) (lf 999907975236206600))) (node (node (node (lf 9740205152083120300038) (lf 7453376426261984362564) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16040730831) (lf 3260711) (lf 102261695610938)) (node (lf 6375596059) (lf 1843421) (lf 3473789) (lf 16844619798)) (node (lf 12819243183) (lf 66527500738633) (lf 123151745089564) (lf 1130534361910591562)) (node (lf 127007486189767) (lf 8121147495) (lf 123151745450024) (lf 108856349065238))) (node (node (node (lf 81605370723245044590002182) (lf 8781695123058330501190) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 5839167571) (lf 3162439) (lf 119853881704512)) (node (lf 55528357437477) (lf 1843297) (lf 117656804573212) (lf 16845881376)) (node (lf 97318457409680) (lf 7315742765) (lf 125351036895260) (lf 114354578259976)) (node (lf 57729259986953) (lf 761917) (lf 8053932072) (lf 127550328864790))) (node (node (lf 2214731789) (lf 135804653068487) (lf 3490145) (lf 117655797940308)) (node (lf 1400875) (lf 15369789635) (lf 117656804573238) (lf 1130500274902138922)) (node (lf 4362575901) (lf 16040902830) (lf 117654858416156) (lf 1044926379994693640)) (node (lf 58829979639883) (lf 3227907) (lf 102261695397942) (lf 7305703377987562766374)))) (node (node (node (node (lf 4630585349) (lf 7674737344151785357360) (lf 4630585349) (lf 4630585349)) (lf 5436465223) (lf 3162391) (lf 7114227766)) (node (lf 85232590831888008332066826) (lf 122610245001371) (lf 3408249) (lf 7852457992)) (node (lf 1062946280693907596) (lf 9076870068535266394278) (lf 117656804851798) (lf 138004682752110)) (node (lf 1613893) (lf 13651122103079349665842) (lf 7113981992) (lf 999913472794427400))) (node (node (node (lf 614411) (lf 8781541999571487998020) (lf 614411) (lf 614411)) (lf 14966972615) (lf 3260715) (lf 1035930175990972474)) (node (lf 14966841503) (lf 6510338135) (lf 3383707) (lf 16845881366)) (node (lf 16040452267) (lf 7047028777) (lf 94561624227868) (lf 882782497342062600)) (node (lf 8486466154191170060422) (lf 974935) (lf 8053751848) (lf 91265370996758))) (node (node (node (lf 1695889) (lf 8781695128555888640080) (lf 1695889) (lf 1695889)) (lf 14698569923) (lf 3342663) (lf 125351439925312)) (node (lf 88859811084653856798556166) (lf 53332287299617) (lf 9060679708) (lf 138004682096672)) (node (lf 30239992635415) (lf 1941733) (lf 102262634922012) (lf 96760244764680)) (node (lf 57730333745221) (lf 2056413) (lf 94565113970732) (lf 792724797103849504))) (node (node (lf 3288604689) (lf 135254830145734) (lf 3457381) (lf 123153356161108)) (node (lf 90068884532267570048622602) (lf 1876069) (lf 9060384832) (lf 1130517867088445482)) (node (lf 105015844126878) (lf 7449976913) (lf 1026943867054456860) (lf 96762929217544)) (node (lf 99740291233317385788735498) (lf 3449251) (lf 117653516058678) (lf 882796792335859750))))) (node (node (node (node (node (lf 286739) (lf 936839987864404006) (lf 286739) (lf 286739)) (lf 14027415693) (lf 3227913) (lf 8053588022)) (node (lf 10256632915856606773254) (lf 66526963769431) (lf 3441003) (lf 117655798104150)) (node (lf 837765199746654346) (lf 129757943210210) (lf 9060565056) (lf 1130514568956166192)) (node (lf 175926222913568) (lf 1657385143260479536) (lf 126450951569436) (lf 909834881834975240))) (node (node (node (lf 319495) (lf 999895880608448560) (lf 319495) (lf 319495)) (lf 7449731147) (lf 3244315) (lf 1035951066443415606)) (node (lf 981886983952621706) (lf 6241869909) (lf 3539321) (lf 1130496974353940492)) (node (lf 3288719399) (lf 1908841) (lf 123154362990688) (lf 1130517868967493702)) (node (lf 1630279) (lf 2056403) (lf 125351036977192) (lf 1071984262045827080))) (node (node (node (lf 1155085) (lf 1044942872669519940) (lf 1155085) (lf 1155085)) (lf 6510223433) (lf 3522875) (lf 1026930672914726976)) (node (lf 1335331) (lf 123710025195735) (lf 9060220939) (lf 138004682096662)) (node (lf 35737416605737) (lf 15638233288) (lf 102258474139676) (lf 5905760264)) (node (lf 48933166964805) (lf 1693419988264583272) (lf 1026943867054456872) (lf 107758045659158))) (node (node (lf 1433735) (lf 12544308438262711230532) (lf 3424597) (lf 109958277005384)) (node (lf 26940786663433) (lf 123709958095056) (lf 117656804573224) (lf 138004682096676)) (node (lf 1414163272302936090) (lf 909419) (lf 8053587996) (lf 127550328438792)) (node (lf 57729796874249) (lf 25636552814) (lf 900814490588217388) (lf 792724797103849508)))) (node (node (node (node (lf 1335431) (lf 7305793452179133595690) (lf 1335431) (lf 1335431)) (lf 15906513037) (lf 3195149) (lf 109958276907062)) (node (lf 50029859676187) (lf 66526426865737) (lf 3408241) (lf 119854821359706)) (node (lf 33538393350187) (lf 61029808136231) (lf 1008916276754251848) (lf 138001864179780)) (node (lf 5033746499) (lf 958563) (lf 981879282806915112) (lf 1044942872669356040))) (node (node (node (lf 9740061023700435124228) (lf 108864402554950) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 14027448523) (lf 3178789) (lf 102261695447098)) (node (lf 2214846487) (lf 6241820701) (lf 3391869) (lf 1130534357749841932)) (node (lf 7449468967) (lf 8121032805) (lf 3624206364) (lf 1130517869235929162)) (node (lf 98531217785703672605851654) (lf 958565) (lf 1026930672914726952) (lf 999876089399148556))) (node (node (node (lf 94567664820362) (lf 999907975236354118) (lf 94567664820362) (lf 94567664820362)) (lf 15101206673) (lf 3473729) (lf 7114227776)) (node (lf 3422904355) (lf 1008928926708973726) (lf 9060024348) (lf 137999849668640)) (node (lf 3288670225) (lf 1941613) (lf 117653515976732) (lf 96760244731912)) (node (lf 44535120453641) (lf 2056379) (lf 125351439925288) (lf 999907975236206614))) (node (node (lf 1695919) (lf 48934106488855) (lf 3318163) (lf 1026930674257133640)) (node (lf 57727649128485) (lf 7181475939) (lf 963864887317676076) (lf 1130511269750145062)) (node (lf 4362575931) (lf 7449960551) (lf 125351037141020) (lf 891803990382395400)) (node (lf 127557309112518) (lf 3162371) (lf 1035922480349102124) (lf 108857557303332)))) (node (node (node (node (lf 106663500660870) (lf 7305793455477668479024) (lf 106663500660870) (lf 106663500660870)) (lf 1062970472298741900) (lf 3244303) (lf 123151745450038)) (node (lf 50031738740763) (lf 52232909840411) (lf 3359091) (lf 126451891126374)) (node (lf 26941055082509) (lf 131407277777063) (lf 123154362794068) (lf 16845881432)) (node (lf 13624713411) (lf 811091) (lf 119852807667752) (lf 1044943972181000200))) (node (node (node (lf 106507) (lf 7674737355146901635140) (lf 106507) (lf 106507)) (lf 13893198023) (lf 3309863) (lf 102262635135034)) (node (lf 6375596055) (lf 1826911) (lf 3506557) (lf 137999849668630)) (node (lf 16040468655) (lf 66527500738601) (lf 125351036780572) (lf 1130525566220091472)) (node (lf 127008023060679) (lf 8121147479) (lf 125351037141032) (lf 5905874966))) (node (node (node (lf 1187975) (lf 999913472794493008) (lf 1187975) (lf 1187975)) (lf 6107603027) (lf 3211591) (lf 119854821228608)) (node (lf 10773096719422698307588) (lf 53332690018385) (lf 126452897726492) (lf 138001997414432)) (node (lf 11879694480) (lf 893029) (lf 7113981980) (lf 5905842184)) (node (lf 48933703852101) (lf 1711431637323710524) (lf 94562295398444) (lf 130849266401302))) (node (node (lf 2214731785) (lf 122060220809414) (lf 3514795) (lf 119854821228628)) (node (lf 58827831894059) (lf 15369789603) (lf 126452897726518) (lf 138001461362730)) (node (lf 4094009373) (lf 16040706222) (lf 117655797940252) (lf 882802288551657480)) (node (lf 12175256455500754599946) (lf 3252619) (lf 102262634922038) (lf 792724799788285990)))) (node (node (node (node (lf 4630814725) (lf 891809489148756016) (lf 4630814725) (lf 4630814725)) (lf 6376005711) (lf 3227927) (lf 8053751862)) (node (lf 120409073901723) (lf 9224371956933029675210) (lf 3424633) (lf 137998104707084)) (node (lf 129753983303820) (lf 8781695141208057757862) (lf 119856096428122) (lf 1130512371275055172)) (node (lf 55531042054213) (lf 2056439) (lf 8053506088) (lf 1044949469739221000))) (node (node (node (lf 1155211) (lf 909834882774548548) (lf 1155211) (lf 1155211)) (lf 16040714439) (lf 3359031) (lf 1035930176930496570)) (node (lf 122058542669978) (lf 6376087631) (lf 3408255) (lf 138001863180310)) (node (lf 12819226791) (lf 128108608659657) (lf 900814488306286620) (lf 891789696731021320)) (node (lf 8486466157489772093574) (lf 974903) (lf 1026938369496236072) (lf 104465416192022))) (node (node (lf 1302667) (lf 102762974726248130400632900) (lf 3195211) (lf 125352379449408)) (node (lf 1035923583015338118) (lf 12986944728738600517664) (lf 94567060045864) (lf 137999849668644)) (node (lf 65424633159703) (lf 15906676909) (lf 109955995140124) (lf 107756703219720)) (node (lf 48933166948361) (lf 2105581) (lf 900814488306450476) (lf 891820483057057824))) (node (node (lf 5436088337) (lf 1108007568553951430) (lf 3424615) (lf 125352379449428)) (node (lf 90068884532267569981440010) (lf 107598678076773038304280644) (lf 117656804573248) (lf 1130534359763107882)) (node (lf 12819218590) (lf 7449976881) (lf 123152416636956) (lf 999895880608120840)) (node (lf 14698504387) (lf 3482023) (lf 123151745286198) (lf 7674737338654227218470))))))
set_option maxRecDepth 524288 in
private def p13887 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2940958139112a02ac01180991172015435a88cd817a232e37b812d0e3922e605583cd0826105c25484990852107c35a80bd08561ae635e88d1116d1ad605280bf911602fa02fc0a5025604e444a88850156008c216871d0dee04b402a806d00d6019402f83cd01b7080406d81970e1d024604880fb9116221421680a5025604e444a80ab00461bdc38e86d5025a02a402a86a9082a013c25586e102160fcc21c80fa8d3f1ae434f86b5009e109e0658426916f008c04441fd869207f206dc417093211640c480150046072406d81ae910b10b4115873391161c721f8c0f303aa008c1f8470b90f61cca07dc12b02721bdc052889500da017c01183cd0036032c00680fb03120d2445c441b88361cb411187348e0b04ac362c1390ded1b0620980548d7f081c38946bb88461bda18ac70b062a1c1235bc3cd044a08a438986b390f61c42358c71d025e1bb2043c0870e6507ee1a481fa859b01dc36a412b916e0b3405280ab00d6017c01183cf0d621adc3628039110a232c09586b90212005435a80e3085a1b1c09786b307f201e403988cd0d751ace0368065073e0e9c186830f0d8209e40e043f987f20372095c2cd00da01ac09583770d8d04ae16686b7025622dc36288cb014a1ac401c80ab00461afc361829706921acc03b8055082a12ac22f81fa8d7f02943588039015601b402f8023079a21ec10086c10312065c18786bf039206bc22c8499082e015403b86b2916f0b3405e86bc910b01ac02f83cf018e033408486b88d9b0f34113822b119d0b36166888b0da910b6036806b06ed10ae05e86d4884f042c07c43ef810a00e4213809a859b0f3c0bc888511a622dc1f782cd00361b82166c0a50d9a021405f80770156008c1ee83cd07b200c420284a9083a022413482ed05990fbe46980a50d9a021401c80bf00ee02ac036805f00460f342158031080a12a41f7841d001a02240c4826904020b3438982d5085910ae00c801d08561aa2216c0a50d9a00e403b80ab004600c42028407095212641f7842d001a03140c688d50e1d22de035805f079e031c06688b691a7070c46b871511a61c3c0ef871691af079438b48d3814a1b34042803900ee02ac01188d301121074254840d11aa083445786a891ab02a410686a891a701b403282690e2e09bc3888195037110ae106870e884f0f342138425093212ac20f842b01122346062888d84d20b541664885879e05e4376400180ee039c09380008e770c341bd4423824a1c02204c06d00d6088c113872b0e760c6e18d837a81bf0d2437b40db861a037a000c023000211bc21b80db000e000c4464001804610242118000845b08b444248cf8db221ec36b48cd82321a7a465c3cd044a08a4361887b0d81029602f80a4823300fc1e78119020d229e4538054874709241d184128273010c09c48c9826a05f245ec3ad1179231e0b78182918b04c40844139879e04e2461c4bf088b12c4222413981a204e408448c1878e22fe1eb849d096212ba200c40108d122f61d983c688db12c423648bb829a060a24fc4a1093d119625884649167222c45986cc9173080438948b782121bda15ec3bd057a0fa245ac713044e1c72459c041014b0f341e780a482b7056c0b248b1824a049c374404f80b2017c02746cb879e0602364c6c90d6202b435940a781561b4405680a70d95224607d8055112210e237cc3cd0df621ec37c43f7804e04a402a841707ee10cc1b4889e915f006402548ad893210ca045c499080d00960128055113a022a221c4bd088522ae1e6887b0d56081c39346c9815e02cc36448a98de20c3c392488389760fa2436c3ad110612ee1eb886d0975100e20184bb07d1002e00581f6914f104c254840c88bb0f3c1b3863c8837089c115872487f7117402a83fb083522961fb88a3882e015244cc3810df90fc602a8413082e0fc41fb840508b2226401948a18932116244fc0cd01b9021e43d872a800300bc0008086913b107c24c8416913702cc05a86c4913300140d7489786921b0a44ac03900761b2a444c025003601dc017805511121012391c0cb0076083410387230e6a007c0c6800c886312a421848938952115215cc21d005202d402a8413082e0fc41fb846108b2092415c81ac912312ac20a488f88520312443c887015200fc357488d810e00bc20e84a90809222e1e7817890eb011443a4485897e1066258848487f310dc02a83f9083122262548412910f02a402786ae910b0f34114822509271cb443d873487ff0ffc249486787660f9c43283c4814f0f3c1e68041014d05ee1d9886682f305ec035817888031004252488387660fa21fec49f07fa11340c14881877e0fa221fc4bd087d0f261d683c890ff0acc1f144678942119a43ec139020921ee0228237033208020e6c87b0f3607343c9487b86321e7c0e8879082db0f3c0b6431983c6072c3cb431386260c641d5487987ae11ec25084b284ef0f0c13b802d046e06ea43bc02d046e06e243ac239040121ce15a821690e30d841f143a38952118213ec27d074609da167c2e505c60f8a0f5c231005a07ac0ca81ba859b0b3c03682cc90df0f5c0c184af0962112a436c4bd095921ae1d683c7060221a624e8479896211e2433c3c707ce219624d8863897a12ea430c3ad07720f2242fc35902960e2a0b1c15b02de058a1e2c3ad0789) (ReplayFast.packedGroup 6 0x12404b80d788ba0c3c1c086ea8093029c02483810e0d029e094812f0dd5012e44c86f4801b0034023c13911161bda006c04f04821ccc11c823d0466086401c8023074a0e7c192804b01ae011c00680910dd204bc07c80a707f5003600680ad0d41011e1ee83db008e084a06bc8a908b9012e027821900de00e400183cf012e025406b804b001a024414bc17d0ded003602782410e6608e410c86a7001a1a9206bc04f04821ccc11c82190df61bc4006c12f0019012e00c818f0096104420784990956116423180d68127069c1d2839f079e042419286d90dba1b3c1a4809284931b4404886a0842f05041bb419783a60724390413f808a0f34100819700220f6c09980cb00e20204439413782820c6a095c023061a0fe407380eb062904660e98730821304dc1bb40d780460f340e781ad111a0922063c36907dd012601c802300aa105c24c845900060f340c780490dd6031c03782d304d206b40e986f2818f010c20984a9085e0f3c08381090216031c36f801b01da035a024c18f0086008c02a84170932116400183cd079e0c3c1f781b304d20b4c037823302121c240638406801b010c01c802300aa013c00183cf0262024408381090216003c063800d00920f741e683d9047a0b44038808305d9012620984a9081a00e409586aa801b00e40118055082a12ac1f9841309521034024801b02321bc4352818f00190466011830f01c60fe2024c41509560fcc20984a9081a00e401186e50d46063c00c800d801a012207cc00300460f340c7830f03660fbc13486fd04660b4a049c30f0c7902460988118809f013c039c88b0e31017e00183cf11910036049800c809f017c039807b1116013a02fc13f00be1ccc096822d016a00e40118055082612a4206846101f2222c3808091042e10ac02740f980be08b401c80b5027e03e414b8733025a008c02a841309521184001813301961024445871488570444095442781961b6a204c3cd10f6000c1e7821707ef05f4388422f80060f3c0be86ec819701141e6822f0106032c1004217839e085a09fc003079e0a5c09c86f7027e060214bc05f0e6603e41e6839f10f60e94192836706d2117404a85868257006402640f9852e017c11680b500721cd41fb80f90df61c4c09f8135081204aa07cc3f7052e03e2204c0770db10fde14b8003079e0fd2095c6f10e0e039c1fb40f982761c4a02fc05f025603e21f7c21b0046063c0e781ae81f3017c07c4061861a0dd202fc039079a02d414b83ef00c201bc09181370282050c09e805f0dee024438987010406080403c81890812109618683728813008c11488a50046116421981af03921bbc38180cd01ce037202cc05900a9101e07383f887eb060438943ef852e0ddc11d82b991161c4a10bc2bb049104ae0a1871881f3000c1e781810e31032e008807080bf00e41ee83cd07b6032c022823b040206240cb8217008e03e40918143009e017c04840f9814a032e14b8003079e1c4c055c1430301029611d8376813b050c1bb408b879e010c09e8109002a0f3411d820080db08d4035c13d06ed017e03d81cf0571016620b808b0065013e38c87150d520a5c35f400391160b34459800300be02940958139112a02ac036806b00460f3406580bd000e03e4027805910f6027421284ab082a22d402a409d813a021435e404f81f2032c05e805f079a013c07d81b990f622d207dc72d0dae106c11080a91155013e02780f900d601b4095805f019602f40038003014a04e444a80ab00460f3402a8413082a12a4255840508be1c74388887b0d7a1b5438988d303fa0014018404f809e032a07cc06b00da04ac065831b00b1032e09580cb00d601b402f888b000d032e216812b00be0fbc00180a502722254055802300aa222c20a84ab08be22541e6809b8dee026638e871110f607ec389400380be04ac036806b079a1ad405e80070006016443d831b1169016605e805f0e21001e362812d0e220c6c38e400380061ad405e805f014a04ac09c8895015601b40358023079a015420a84ab084a10e4388887b0636013c02c809b000e021407f88970d8d016635a8003082e126420f8413095210a405e80ab079a026435c86d4809f02f43824003800610b402786cd0db9013e095813900be03ec0298093012a029444a80ab00da0164032802301521024110822711561b0c3568725009e1b94085801b019603e421d849907ea101c20f800d006222dc0c481c304d206e2204c0a900a6024c04a80bf110e1abc10d81f502161ce407e86e70e4610ec24c83f481f71be411386fe80071ad405e812b0272102446586b5017a102404a805f014a04ac09c88950156008c1e680550826105425484ab080a10e4382842710f610ac04a80bd014a04ac09c889501521a7c38e80fb014a04ac09c8895004603fc00188d30061109e36b80a90d56013c21386e28813017c095806d00d60c6c38843ef80da01ac1e68377045a1cac204870a817f0f342494091879a1c4438c887b052e1c4a02fc8b3085a04ac09c83cd079e024405f863b0d6a02f437b871d00be03ee1a48712817f02440558023017e1ad405e842b07de1af205fc09301f502460488885085a02940958139112a02ac01188b9119e015446680be919f02940958139112a02ac20a84ab084a0274042888b0d7922e60488885085a)) (q (ReplayFast.packedGroup 6 0x15420a84ab08be04e400683cd0136022400281370e21012e0448005026604e4015800d0072008c1e6804b1196015420a84ab08be1bdc39980930e26011406d404b8112012c00240a7807e01141094089800a04cc00183cf03020222049c18f03f902260498089012208f438840898126001409c80891196003401c8023079a015420a84ab08be026a049c093012f02cc35e4093800a04e404488cb001a00e4011805501261054255845f0e3208e4389818f03ed024e0e78089001a00e40118055082e126422c8733056e069c1e6839f074e09fc35e82710d0a0dbc0d84089848208fc04880890e21024605a8718811308ec12086d50486001409c800d0072008c1ee83d905d2022402a809105b61c62048c3cd079e18e434480f70ded0226002813300c30184023c417093211641f78712800b000c1e788c9000900ce1d6817a800b00341e680050432042445a80330d65001600287150072000c01183cd008e1c6436a8233015a042416986b104d2015420b84990d7a107c04b4047800a1c54041800d0072000c01183cd016a011c08486b10e66015420a84ab08be00cc388802d10f61c4c02780710262029a027c3cd0086037c28f40338e6600cc3764047800a1c54376800d079a0e941cf8231046a024c3884015879a086400182d1001a106c3938203049a1c7c07d872903be15a2002c00504320874110821b021202fa002c6ed000a00e40018023079a0054169810904d21ac40234033879a0e941cf81a7011100560068039047a090411c87110e661c4c187818f002a0fba002c00d0072008c1e6804f000a018c38c86ed0e2202d443d871302121ac402a8413082a12a4255840508be07dc46b803280c70f3410f821b010d0016027800d0072008c1e6806300de086438c8711016a21ec11f87130d621ccc02a8413082a12a4255840d08be07dc0028091014f07ec37b4091879e024408380a70d5100ce01180050066038c37040a782160132027c00d079a0e941cf81a7009e0424192805d8dda0174399404f834e00341e683a5073e1bb402780938e660226192805d861e0d9c346404f80de0874006803904761c4c0c7801500c20fba00ac4570956117c0fb400d80060f3c006807700f21b5446486d2801b222c02780890272005400683cd0e2221ec09b86bb116a0172027c88b001a0054044813306ee000c1e6804f05a204fc45a80928113222c0444097810a22da044c09706c600541e687110372022204bc00d0e660274027800d079a000c16982d10212005416a826900721bb438887010daa21ec03588b1015a1c4c35e86f700ba07d404280cd116e107421084a9091610a421e80c5012a03fa049c00700b90226358805d809e0f34001800d05a609a401c8023008f1af404280b300aa22740444015809e0f34001800d05a609a401c8023002a011c10b8733111608ac38087170daa04a40e980ad00aa104c20b84a90932101422c8031000a06b2023c015034e0034027803900460e941cf83cf00ba1ccc192822b008e029c22c8499082e015405680970da61b3c18780e70b41017600680d7001a005402e80f90126088c02783cd00060b441ed8377028604f438a87010e261bdc10386a9023a1b5412680a9022214fa07cc12306ed024e006809301af074c04e87168127005402783cd0006003416982690072008c04980550826105c2548499080a11640d68189000a063c07c80330e0e039c3784093815a0ddc0a186d480bb0054006805d042e0126024873280bb073c10e8015079a013c001800d05a20b5416982690072008c0478733014e024c04b805d00a9024e1cf81a7074a0c9406b408f839e087401183770246050c09e86f70dda1c0406680e7011e06b40c4818f01f21c4a047c45b08de10dc21280dc802b069c1e6804f00060034168803900460f3c00a813f0266012c399841b011e04b407e805507ea0d2404940fd811a1b22049c18f082a12ac22f81f8811f04e41e78296809704cc1bb4015801a013c01c800300460424399822b002a012c02384590932105c02a80ad011e1b6436a8135084d023e00681090e6608ac01c80030096008c027804708b2126420b8055011e025c0568455095210340f98093115e0922023c22b034e0f3400182d304d2008c0238189031e03e44548119036103e61e680c7808a0802025c3cf024605f4358404784560f3400182d304d2008c0d681b303a60c3c3794015801a0424399822b079a013c00182d105aa00e401181cf008e0174025830f002a04b402a80ad0d9d012e011800d009e0f3400182d105aa069c0848733039e0174115839f074a0c9401c804b08b900560d383cd079e22a4187804504021ba400a88c480bb08ac1d14047839e069c00681090e6608ac1cf83a5064a0f34027800305a609a401c8023031e06b422c8499082e011c025c09700aa048c097822e801b000c03783cf009e08f41fb800300de0f3c0278233001a05f438a400d809e0904399800d0093222c1c08700808f0da422e400d809e08e415c8047009e0904399800d025a01740378039079e0d2402483690c79012618683ef08ae0554255810b087203f2023c04f047201bc00183cf07ea086401c804f04821ccc006812d0046025c02a841709321164063400d808e013c1208233001a1ccc11c823d04320e941cf83250096) (q (ReplayFast.packedGroup 6 0x7540348057048e094442c425b86460e8418f424987660f920c5c39307d1033612a80cc800b062c0024241829a13fa11ec02d0056072c0f2876e847708ec140828b0a1908ee28782830a3508e6270802d099e030c3f1423580ca00b4424830f106600dc42d42338106209a117c02d0f421d241378794845b060c115c0a90989089607087808443019c02b815684370bcc190421980d2015c1284027824e009a0cdc25b03360eaa10bc3cf07c5084e0cf820785de03120fdc2f303f505a61ab836705de05a41a5420186ca0bc41a541fd815a12420fdc33f060907e643183e681ef0e5c07b41f78116127406b41f5807e010c1af811e83d704ac04241cd85de02fa0e0c33b01b506fe1938306837b095c06f41bb810e0ffc1c2413182620d320dcc4bb07cd06ce05084a510c10166022804104b201620d8c3ff010d04b61d6812c835f0d540d6c36f011612fc0cb40ab807a089405541a785b20b743ce419787760f9a065c32f0196063e43480da831b05cc0a5886e83130e1c0acc3ff0945024e14980930815054e016827c80a708dc029405b82b2016c0a9418184aa0a0406f416b86ce0f9a09dc13b02fd059e0b7816680a706640294169818a050e05684868283021c1ff838a827f0ecc1e4813d8766100c24d413988e211cc232849f01be0e4c1e4413785ee0bd400b4131812e0222014c2a7005104b645f83c48257127c1e4402984ae0a6200ec2b300b1001600e81c90052001401841298246207c0ef8816824707240e98818823b0bac1f082e68233096415882c700a9020e0418156821302ac4474037828605fa003c037000d009e01383f8820f02bc444410584ee09e207fc327039900060578000805f079418c4023804600ba018c0230061013601b804c805300a40d740fd805206ca06ec02701b903ee1d8826281f30ec413340f78762099206fc3b104c1036e1d683c681af0eb41e540cd8762097a065c3af060503161d782fe817f0ebc18040b5894211fa059c4a1088102b6250847a811712c404540ab89521b02054c45308a102962298446814711dc23a40a188ee11a204ec4950911026e24a84808133125423e406d897a01b204bc4bd0905024e224846a812312e41eb408f896e0f5a045c4af07ad022625683d6810f12d41eb408589660f5a036c4970739018e021887c80c3010c082405f879e05aa02ec3cd054101661e682a280ab0f3414f4053805a06ea028c3cf02d1013e02080a2809701040504049805a06f2023c02d037d00e60cc8876806b0d8408d4015805a0702006c88b0017000c34c4007914e0132001c0031165001644984048007000c03b80790da6017c166800391160014001822d000e0f340054003800a086400181370282029438882230e25000e0258049002a001402880530432000c01183cd001a1adc37687190e22039c16982690d7a021445b841d084212a42458405086a00bc44f801d061a0162006c04b000a08640068003079a088c11487190e260b4436a8207040609343548197015215a200ac005000e0f34027822d00171ccc11582270016011c00a400b879a021a002c88b000a003401c8023079a025c00581390d76015420a84ab08be0174030809900c2017400380970072008c01a8005001604e435d8055082a12ac22f84130952103400687150e66024c389820708561aa2030c6c5001501760038097007200d4002800b02721aec0a08715046a0dec09b830d062e1c441f8871a80b307ac387400b80ba001c04b8039004601643588055082a12ac22f8035001a0f3438a87110dda21ec0738713001607ac387818d03ed002e02a84150956117c186800b07f101761cf8059074a069c192800d079a017202cc097009e012c0028423006a00e401180550dda105c24c8433046a008c0738425113d013e025806d0ded012e0038714806b222c0244007879a001c10c821d0442086c05f809d006a011e43d8712806b08743884007911600d400183cf0156001c0258047042d012e04b80070092011c00280390dda01ac09386f7019a04ac1b94047847e1c42003c88b000d00d6002804a800f00140258007013a0014003821700060f3401a809105a609a40474035839e001401c8023008e108c02a84130952101402486ed01ce00d2023c049008e049c3764047800e00e401180550dee022c09e873b008d01260028700800f0014003804880971c041c08732800f090444d806f00060f3c0c0823b00de001401c8023000e1b14002804b0e660e040278700809701bc00183cf0482012c0be8090809701bc00183cf0302012a027c00300de1b2a025c1cf000a00e401186ed0e021b8409380e700360162003c42300c20152002c00d00060f34002802b0266001c10c804b06ee08b43998227009e020c03883710a3d013e1e687370e5e04fc168404b84320f3410e82210436018c05f82d1026e04fc392400781fa00140998003079e05f40278007000a04cc015800d000602241bb87150e66020c065804b00e1022638a82310e21013e002813300060f3c0c08007000a04cc09c800d0072000c011804f02120222027c007000a04cc09c800d0072000c011804f0113232c02a84150956117c37b87150e66032c0498712809f08d438a400781fa001c002800302661b2a025c04f0e25001e01c802301120014099804b000e) (ReplayFast.packedGroup 6 0x3e0e1802d047607943e5826d0a29002615b811d02a6070c004823b04d61452004c2b702a600ac00781cf100e1f4413887f101c6139a003c0010442001c004807500320adc0a981cb04d60b9c00f851a803300b415b81530f221e4c3a282d704da0b9c28d4009856e054c0168009025e00640f287cb103a09b40304019805a04bc15b8849103e1f3410f80e7024e03f417387e305b6132c0834009856e054c01581d3039e201c3e880731049001e11080010042002400c81c903aa074c01180370f861f1c03c80e70f6e1ecc00d820d0162001c3d44037800208840048019039207540e98023056e054c01b8073105100de0008019044200240e481d503a6008c13882b702a600dc030812280470adc0a9802b0f7a1ff44058271006d0066000822100120adc0a9802d0056006440087bb03be07a413687fb006e201200cc00104420024016802100321f343e081df00f2039c09387c50f6a1ec4101801b01621f2401180ab08090066000822100120adc0a9802d003204a440f81e904da00dc41140198012039c00082b702a60064026407384e2018607384e6803309b427340098442000415b802d00321df43c98747045202dc138806102a60c9c264869d00561dcc3a3802d0f26008427f851d02a200244334061800200b400c87930e8e09c4015877304421df415b81530f4603a4273401980020adc110815300c2062c00c826b0049006601687450f2e09b400c4061856e054c01680610ef21d14136802480c30adc0a9826b038e00dc0128776806f090c105820d024213bc193851d09fe217c0ac88bc804b0904273401f85b21d5200cc3390a39000e0e98002801f0adc0a987570f361d1c16d82710a35002e15b8153005a1d4c3c981a70e8a09b428d4003839e075442c4001804a002c15a800f056a0004001806700ae01da007c00b003e009400082ed03a6072400180670056008400783e304161f1c3fe8123040a01e409387e1107e02bc1b0820f044601843d680191021007e012800b0002007c01b804d805a019c032817f105d00de00581df004a013417180010006019c02b802d00e61f7c01b812900ef21c40aa4037805a1f140578077105600b401587fb024e000c03380650042003c01b883d07c608141b0820f106a01843d58227101e006600c80fa80e70094005804d05c60004105800307c501360008003005a213c0ef81e51076212c104815e8003019c0168001009a01cc1728083104101ce0168221103a079440f404d80ce073c0e9804d05ca0884412404d8466215a000c02b004201e400081cf0392074c02680e700e6211442b87d30fe61f94106801b015e001c3d7407380ce0194172817f1065013640482e5100d0006016802b0002200c172812e80030004073802d0fde07a402640018222019c032802d01ba00043f181e500e5000609380e70002041c2668339117a21944404111805a1f343e781e505ca1f2a06ec24500ce0194016807382fe20b41728830801700b400580ff00e604bc3c8876104421de4070802d04421de434d84ed070205ea039c07300eb019c032817f0f0501ce01680ff0056072c3b8876304421dec070804d89da00f609e88bc803f0ad4176400b804a01cc005801e800f049c0648117000e01340d48411115a037200fc2e505c606440338057005a0084007803d0f261d1c3ab87650f1602bc00f83e3040a0d84107879902aa01843a082230efa05f403a8111000d00f617282e3032200f4167802d0ec200ac3b7806700ae003c1b0820f02aa018439f87790222038426f403d8386019c02b802b038e07443b687430ea21d7c3c780c9015e0f8c102835d06c2083c3c3834302aa1cf401e8223061a1ddc03a802781c2009a0c5c02d031506460348065005a0e9c1cf83cd04f60b4a0c5c7810ef207443be417d8056049c09287688017082c012807300160b3a088c111022e1d6a005c06700ca0f3c0be800a80e7019c01687a10f2a054c11781cb038e1e743c6820900e60f7c04184ff0efe08340a5812109dd01ce01687950f42071c3c681cb0f3a01cc0afc20b07c503ee088800681470a9c0de402582be028c29381c300d2015c28b828f004a03ec3c581c504a21e6a07dc0a30a4e145c1478025038600b40ce821901fe035c24e849b08ca218c0c580fa804b028c2938517051e057c0e181cf00d2015c0158251100e00943f8415f814606441218527005a145c147815f025d0646051806900ae070c128802d00561ffc0ae879082bf1e4c0aec02501f904be016802b100208f43ff40fd8fde07943f6406d80da07940f3885080db21240f4884c804b038c2744009861e04bc45188a101fa00240c98191004a057c0ae83c500da126a131c4010789028e16a80a284730bbc1a980be8147028c0e1806900ae094411c426185e60c1a12fc3a9074209ea112c2250ee908e612382610f3508d61a3834505e60c22051c239064e091c0e1825f03a6098c06b84a501460b8403b806900ce015c0158251100e1fc400d80e30192008c2028431046a055c41242358056201c093823501b9098e12f81d3048e070c03480570056094440387f101c613b212fc261048e070c0348057005a097a130c2910516146212fc251109108e6123825f04c207a4016802b100203ac11c4261838601a402b802d04a2213212fc1d30386)))) (q (q (ReplayFast.packedGroup 6 0x1f5a00cc2c3058a0ecc282801906c6039a03dc0d1064e09340f74019805a00643ea827110a1006628283c909460ffc06884c7005a00ac19f850309c20d5c03d8385029e090c0f6819d01960064076877281cf0344016802b04b61384193833f0a060d5c11581550f4a039c406422b86ce141a09fc153027e142a0a9c50b017e13fc14284fc817f00b40a9825f056e142c007802f0a09003e016802b001603ec193800e80c302fc285404d8456013403083330b6502761b3809c845f0ebc1d8867e845b164c0a585aa824b0eb446040a390c22194064407d851a028a01dc12500fa00ea115c32f00c108a61ab8222841f0d4c03c41ef805a07bc068420b8112220c2218395039508160618204820b096408241ff841e0abc1558562820b015412c8104803b07fc00e420386a2082a0e9c361040502d61d880b4839705bc0b241c7856a0bb41ef8210838b0a7443a40f1838a03c40e981cb038e1e220e2c1c50452077c0eb8790845320dc0f28784838b071441c4227856a0d7412681a30421089624e84650319003e1b1800e80f30eb403c408582ee0d64042422382ea062a10fc175010907160e28848821b0d44086421b86ce0da434b408386ae0d9c0418190822b04541c2403b80762242095c2f3025508660ba8544842b05342c6415183460542097c2c9023a08c413e412d826e04ba071c28d0259038610a80e10e9e038c3ee40e181da03843a642158fb61d2c07387d883d706dc10d41c983d60e1a0e2c0f103b61e4a097c35f061103c6078878b039e2102078c1c503921e6a077c28d0bb103ae14685c6817305b405c805081d30aac156853281cb04bc07280eb01d204bc07280eb0eb9039609780ef01e203943b540e981d21d62109c17302ea14fa0c6c255050a037a079c359031903ae07580f301e21f9a021c24d03dd0106021804102d9007612e801c841f1934156856080df0cd4037417d855a0aac2b740b386a205f203dc3570165001603d800481970d5c0654163877e05c40dc40fd82de058c0c180f501f908360b7886e83f705140fd40c781aa08e201bc29b018d007600e803700a902ee1af826080bf02ec02f412f825e08943b3412f825e039c07187ea825f1fa407687f880df01bc147812e84170d9c1a641c1877207020a8c35d061502761a8820b013a0d2c0a8838f0975082e2618087071a0f9a023c231008d081e1d882af011505660ac838a80630cec19783290b99006e00d8030809f0a5402741338266055a00ac2370332005208dc3df023502fe14380be840b05d40c2409b8136130a0fdc09d03f5080e1e6887e815702ac1a54201805a09f427a415982b2036a003c00709d107ee0fd80f50235001e003806900ce0dda003c501029a001c015802d04b60004287833f0a420d5c293832702aa0d9c29240078a46149c1da81c10936218c00341fd9102204c13887be82270d4c08941fb86a607ea0c8c353040d02f61af80bc83170534437404581860ab416f403f807e011410a41818302062a05ec2f7060d017e05e805e830306041488190831f05cc0c741f7875a07da0e6c16f0309056e0b7815a83231824305828d0c21062e0c8861e8313062432586510516196a0c4c18b051e0a34322400f801e0922090c121051e0a1433541218cce0a243394049832a0122089c2ef069504361b3818901ad020e23c808280e3093c125807081bb0f0c1d5802785f2009a04bc2ef06a6025a05fc2bd01ba130204bc337024101de1b3833306b60ebc03b808b011202fc2478097070e04340fd407780ee123c23c8419039a044c0fd41f988ca037a08ac1f90919041e1b3810680970d4c199814d00960732087c14d03f901de1778387021e045403b81fa83fb0ccc1c3413d86a204f20fdc2ef069907460e8838a83d707440c141d585e20f041b280d9062107461ff844e8387052c0a485a4834f0e1c0d3848c837b05241c341a983e6067410841a790c605ea0cdc14d0b1d065e1b380c8827705b409d805e83270d9c1df83e4816b0edc05a401f877e007a0c8c629051618420c5c18b0c99063e0a3818283170a4432141818c2e0a3c305417d875a07aa0bdc36f032d057e1a883590bd5050e1a8814282bb08b41f34155831222f205bc35d016d05461b3834b07220f9a0a1c3590be104f61ac83570bd904be43483c482570f0c1d54129830a08ac440412786de0804242819682470d4c0c78206824303544354117851a1892088c2ab0aa5041e11680c880df0cd403740ff86c6032207ec145023502fe177835310f202fa07dc3c3064903761d9812a81a3000427d40c9877e0f9a017c329005e003e00784c0816f068c0fd40b5850a07aa059c32f070d02be0cd80c681571064041c48f070900be1dd836907c9000e001802e80f3022c24e88bc80ef050c05f407582b6230c1f3407386ae1a52037c353042501b61558180809b0cc4026406386520cec2d84003800603fa017c0030f3e00bc3d14003800601b2030c04d0cde0cec2d7404d867a0ce42e8404b83fa0e1a01bc0bb0095009e17d801680470344031402186e601bc1ba401f86d20f9c26080b3016a05841cc831080330324013400f893e22f2005c02d00560f0c190400786d2065a000c007056a0002004c3b7079100060e1821900020adc0a9802d023a0024005812f001e21243f182db02b9) (ReplayFast.packedGroup 6 0x1e06b849d00c601fc0ba80070a9d01fe00385fc80fb0d4409240638bf605d42a6406181ce02ca017c0ef0bb500a607280be8017045c30c40098772002c00d802901b6129c05483d50012034c01740298016034c32782af0ac9002e00480d30052018c0308359001501861dc801b01b6129c05488bb0b2100a606980090051015e02b82ab055e15fa014c5e300c60d64051400981a60ee400d8361001200ac000819d034600a406d849d094e111423280a901fa156c31a8633055e0a3c07c4029803615943278649055e0a3c13180808013034c00480290772006c06d84a701520b54030817501f601f445d85ce80fb0ee400d80db093a0d5c00840618772006c06d84a70152126c43184d909b6160c29c80c911020d5c1b6836b029a05640c380b100fd00a606985650012193c157865d00520184068402981a60d8415a85650b5207041ab849d08da193c15780f7033a067c324824d042207cc112865301c604ec04680290caa01b6163811c801301b4069807d00120abc156867a801305d4004869101a30d5c051c01b00f101f62bf85390772006c06d849b087e1274232857105560a341dc80a300fa037c2bc839b0566058406c80590b0d01b6069865d00da19641dc801b0c9e0d5c068406d8aca196415683b9003601842d480db093a126c232843f0c9e0a3432783cf0a1201b406f82530736058406c802d0cc100261dc801b001103de1dc801b01b6127423c846501ee0312069c3b90036036c24d8863032d02be15a83cf0036048c037819d001e093408e8211025e07b41638275015d020607f80f88013002406d402b83ea0d74000802b0342005c0818035023e034c0408132802b02dc0d18227049a00540f6407f80fe042207fc19d000100be45d802f0b2103ee45d85ba81db1654008852e81d7053408640e987da074a073c17502de151a072c17502e614f2032c33f00c9038e165811c803b0acc00e40dd875a08ba068c2ab01c502ae1a880aa800307d400040cb86ae0d4431540bf8a9205dc2eb40b38be605c42a4406d8cb2193c0368652814715c40c6857480c7018c2f181770ac9018e0b981750a850186030862f02e21592030c17502de156a02cc3cd00b2096401640578cf60ab42b84045808a0abc1538550808b1854154854c8087155c157861c80631764103853c8017002c00dc01b00620cec197805702ea169a018c329067600c4030859a8063006c01880bf00c500c6031803100360cec1978045050a010a031c01b06760cbc2e78367014500c6018801b80360c9c0a84061803602dc031833b065e16dc29b8061055e02d4021c5bf064e006c0db804280c7006c05b806306760cbc2e385cf008a166414680b280d3030c0c24063803601a405b832f00c503062a682850a9d02ce1dc80b2817f0cec19780eb0089024e0e28092813f014405c817e80bf027c02f805c8127017c09d407b8c4e0a3430d40718a920abc2fd406780e2185c156854c80cb0f0c0f5406382fa019433c401f80f603a42da401b80c60c9c02680bb00360ce419d85ac80370ce4049801b067614c415783ad003e019a049c35106b2179a03dc2af055614d2038c2af022101a619d83290b920aac2dc40638672018a033c33b0b4501960be82af0af9018619d83510b9d015e19d8536808b0cec2db40338bf2152c304801182ea081a007c011077200cc323800f008900ce0268057117a129c0548033093e12741d6835706ce01841ea8183029a0f542b582070b59018610f856a80af013401983670cd9011645e849b10c605ac32440118c1a004401983670c1d00f61638119020a066413e401986ce0062017c14b03050006000812c804f0004013402d80020372015c001026d00960008070802f000400b401f81e60854437401b8426157c0bb85de80330ffc1ab81fb070d00461978610801f0cbc325400784aa07e2002c0d9065a007a000c001000e144c003800109e2006403380570056138c0ab81c1029a126c431800501ca0d1407f82f3000213c40338065005a00ac07d817f03fa1432002c00109c60cec1dc802d0056004428881a5068e0d5c40d88230ff21e040ac821d01b20012005c3b90249001e00580070032134c2728519029a05d41fe81c08017001c016801b004a00f400584d504fa097c15b800f005e135a005c3b900ce015c016802b02ae011406d832701ca139c194825f001613aa022c01902ea0ff201ec01b050a0094110806700ca05fc40a40258036001c00c804502ea0abc012828503660632012c025005a09f412f82b7001e21b401e8031069e06fa022c14d099d006e003804500c2006426e800100ce015c016802b09da055c06c87dd0f721fd43b580c301821fdc3f3826f0126006a030c0610031011600c804500c305342764045803213740ba852b00ce015c01584ed02ae039419f852906ae081c22581828013129c0548204800f13e400482b70402001c01680448013001c016800909ea13e4022c043076e134419380db049a1274232802d03da067427982af00c1002627c802d04be003c01784f6800f13cc0228007050201b405084a5001213e2022c019000e080415b84f909e60aac1468139008a1342030c2850199006600c8007017e018427f4019803202fc27f401982a6142c0348067005a04fc03d8019061a0da41bc885304e2)) (q (ReplayFast.packedGroup 6 0x440898005007602d2002c0bd01ee00441e883d3007600cc07d82b100ea00c400e8005008a005c0248467033a068c02c801501f1004605e80fd01f603fc008844b005222ea01dc03b022603f401d80e702e603ec15383b10116112c0c780bc807703ec01d80e500ea0a9c1d880bd01fa088c07f4075805600c2022c0fd089a22ec05e403b81fe03f40b7810b01f6025401d80f702b601d4222844b06fe231a01dc09501fa05bc15383b101e60114008808905820afc225844302ce0594067886f00760732000c001014d01e600080788017000400540a38002028a04bc001012d01ee000807a80930004024402f800200ba01fc001007d00b6000802c8037000400d4029800200a2004c001001100f6000803c822b000410d41138002050a018c001006104460008674821b000431841098002196a083c0010a7504160008580820700042a240ff8002162a07ec0010cc903ee000868281ef000431640f3800214b2078c0010c0d03be000861e81db00042e540eb800217a2074c0010bc9039e00085f081cb000432040e3800217da06fc0010c6d036e000856681b300042ae40d780021702069c0010b25034600085aa819700042cf40c380021562060c0010b7902fe0008572817b00042ea40bb80020d9c2f840b581d200ca058c361034a084203cc65f006216140ba85d10cfe004403c40a9829a074445d409f81e207b4049407f856600ca034c0b1019100d60cf809280670004019868b0cae15ec33b85c5075e0abc1144033813e000403f80a90066054419380090cee012410d868f0762026c1a88069091e03d401a83868153000403f80a90016188c32b814d020e1a3a054c09f03ea0d7c1a2806e813f01fc00080a90012027a054c5970b4a02a408385c2813f000432b80010cee0ec404f854102be088a04fc3b101e501fe000807f02ea195a03fc0010af501b6196807e809b052404f400b801614ec15785bc8017167c036804d064e002a036c59f077e16ac036837d07060572036c59f016a0efc0dc83b10b7901362cf83bf009a02d41f384c301760ffc036803d071102d61b385d4809b0134005c00b0ba902ce19583390091029e1b3868281270004049407186ce01c2049c64b012618440a6856d02ea041c338407189820f9a009c2b500260934053406f817a01c4183401780de07d400b40b189860ffc08740af80021942033c16f00cd02a60e1819b0bc101d61df807481470d9c2c5409f865a069a04dc3510115002e1df800a812f16ac29d80c30b95018e1df806280170d440054093800216ca033c14d00cd02161c6815c81030534106407f86de075404d80c880fb046c081801680f715dc0d5856c80f3112c45d4073800219f2033c367077a0572031c173028e057202bc31d064208fc0354035828a00d200fc1ff00ce0efc1ea801f029a05741b38056809301cc031863f00560122039c69306ae198c2c48681055e0ec40ba818b0ba501262c48049055e1a02024c5ef0cc6012407940638b12198c0b785d31176112c340820706a21a5a024c3b10d01011e0bb8062807300e40238049042101460288135013d01c617a801680df0d7c17b830880db0d642c9406985e204c2031c359036206f201fc5ab02ea14ea009c013034a00fa030c347068206d40f6404582de082a021c419069900f6116814d02921792019c33f017500b6016856702e218c2018c35100e500be33a8681035619a2016c17502de157200dc01b0bca006c10c40298cca05d42c54009801219dc1548572803705dc0b985668007000c00d400f90aa003c3d340278786009c19240038006069200dc029003607a40ee81e30f1100a600d802903be075c3cf40298f1e0794421401b803600a40ec81db0f4500a63cd81e110b1006e423884103ce1e2a00ac1210d0e1a0c141867080070654001400f839e2172005c3670229002615782a70af5001e23c8419032206a408940018012000402180010012001c2ab801b075a22f4253849f0152002c04285dc8017181401585f5118e05342ce400780120004021800100120ecc302855702ea006c065812480030024003800100520a94005803d0089002e0148009000e0004126806d008900060058007001200a400d8001002a01c401685d9005e003a000c07107a20ecc00080db0346127401980ed00620a3c075403181d600be30982890c1100a60058009003600bc014835100f100be01583b300c201f2016c2af018203ac297400f82960432005c0090016003c30c82af0aa9003e004800b00e20f441ea801b0766036c24e800f0062025c076400f81b6128c1b080188017002400d800b019601e2005c009001e0024003800b005201840318361076602ba005c009001600b43108619019602d2016c01b041d002e004800b001f18040ba85548017001c004801b00c2018c1d9812300de0674007824d03da04740e381990125001e00480670012006c003802d0052002c0c080b700f60ed40928355005d002e004801b000e00b4014800a805b00ac000806103460604005c35103ed001e0038009003600b4107800a805b001c004801b01ae07dc25383530152180431280690aa9001e004801b0052001c031828d0bfe05d42a9400781ae1274031849b10c6001c030802d02ea07e412b80e90aa100b602083cf03f2094c016817b0c05) (q (ReplayFast.packedGroup 5 0x4404880a5013612fc04e81b907d607cc1ca82b70396023404a807f0029000600283670006001c1d88005001a006c04d848f097e00440078001011e028401e8389070e0024009400f801a00040028079001e00941de816a8027007400b801f019a035a004c00d00b600f400d8003016e0022003c005015e0d9c009800d01d6001c0604013815e02fc0ba80030022037c060814d010a0202006c02b0062001403c801300320d9c01f800d02ea01a4061400d80f200fc199800505de00c41e780af01e2003403680ad009203140ce803506c2093415a821103e2027c030811d033200dc1894013805601e40028031075e000c0448863000605ac1df80c301e2088c065400d806603c2005c115022600140248003009a030401783b1009206bc00240018006000400d803d00b60026024800502260454010870d0359000602d803d00360f3c01c82f30256004c01480f500820f0c00181130046019402b800b064e0384006812f00d6009c139811d0486001400481410762000201cc00300f2037409e80050036021c045809907fe12fc0078039032e032a01cc333018d003e06980bb001e03a2019c3bf00e100be0698177020d00661e783ed10e201fc00c80ed007e025c06882bb0252032a00cc3cf07da21c403f8361000a0064015807880330d9c17783330032130c01480f504061064247800f02120aec0c980f0805302e4027816c804b01dc06b401f83c6024a00ec1d90125005e19e8092802b0174019401384b200ca007c357021d00260dd8385071e010c2474003802a000c03c800f016e024c19e801707a20f5400982af0012036a009c3d107aa02bc004c14d0391001e03180ee8007001401780d50006040c15780ea8007007c0148361000a0a941e8833306ce000c087824d000e123a001c00506ce0ccc17782fd07a2024c1a3800303e60d2c0b48419033e123c08780ae8007024c00f800906c2001417e82a50232007410b801304ba015417280028027017c1b0821705fa004c05880250202014403e401d81260ccc17e801d0162090c041819f01be044403380ae805f0d9c0258029815e0abc06d401781460abc0004015820e0abc060400f802a0d7408a8345012602cc024801f00120a940028021001e046401c8855005e0abc03d400f80920bc41a28093016607cc02980ab0486003a00ac049003e0f4411381f3024e0012006c09700220034084810502ea22ec225820700e50036006803d012e024c19e8247003602a404b8093067a0e2c24780db040e02ba006c093048e07d41af806f046a004419383ed012e00340158871005a05e410480a9031220ca008c351000b) (ReplayFast.packedGroup 2 0x500020d9c06d80070762000c00880d1001e0034074800b008e01dc0048016801f0d9c06d8003021a058c0784009816e01e2000c0070762000c00880010012036404081068013001c000800507620d9c001802d013612fc06480e30006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13887 : (runProg 6 (evenMask 217) (s13887,get4 s13887 0) p13887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h84 h90 h92 h94 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u75 := (R u92 (R u76 (R u74 Z575 74) 76) 92)
  have u80 := (R u92 (R u76 (R u74 Z584 74) 76) 92)
  have u68 := (R u92 (R u76 (R u74 Z586 74) 76) 92)
  have u108 := (R u92 (R u76 (R u74 Z588 74) 76) 92)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s13887 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7614 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1923 u117 117),Z3337,(R (R Z5437 u91 91) u96 96)⟩,⟨(R u71 Z363 71),Z2243,Z3789,(R (R Z5781 u106 106) u124 124)⟩,⟨Z1051,Z2582,(R Z4442 u96 96),(R Z6500 u31 31)⟩,⟨(R (R Z1605 u91 91) u127 127),(R u56 Z2888 56),(R (R Z5040 u78 78) u124 124),(R Z6837 u68 68)⟩⟩,⟨⟨⟨Z88,Z7715,Z88,Z88⟩,(R u7 Z1987 7),Z3427,(R Z5475 u91 91)⟩,⟨(R (R Z646 u73 73) u78 78),Z2345,Z3861,(R Z6044 u80 80)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2663,Z4650,(R Z6616 u108 108)⟩,⟨(R u102 Z1744 102),(R u121 Z2955 121),(R Z5110 u84 84),(R (R Z6878 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7808 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z2023 71),Z3575,(R (R Z5582 u117 117) u124 124)⟩,⟨Z772,(R u63 Z2417 63),Z3883,(R Z6208 u75 75)⟩,⟨(R u71 Z1174 71),(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4929 u78 78),(R (R Z6727 u68 68) u108 108)⟩,⟨Z1817,(R u57 Z3033 57),(R (R Z5163 u84 84) u124 124),(R Z7241 u75 75)⟩⟩,⟨⟨(R u71 Z325 71),(R Z2159 u10 10),Z3689,(R (R Z5643 u96 96) u117 117)⟩,⟨Z971,(R Z2479 u64 64),(R (R Z4138 u84 84) u96 96),(R (R Z6368 u31 31) u82 82)⟩,⟨(R (R Z1363 u28 28) u31 31),(R u126 (R u102 Z2818 102) 126),(R (R (R Z4981 u78 78) u96 96) u106 106),(R (R Z6799 u68 68) u82 82)⟩,⟨Z1834,(R u126 Z3202 126),(R Z5239 u96 96),(R (R Z7464 u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7627 u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u102 Z1961 102),Z3357,(R (R Z5444 u91 91) u106 106)⟩,⟨(R Z515 u12 12),Z2250,Z3806,(R Z5819 u117 117)⟩,⟨(R Z1075 u117 117),(R (R Z2611 u82 82) u122 122),(R (R Z4456 u96 96) u117 117),Z6516⟩,⟨Z1659,(R (R u56 Z2902 56) u64 64),(R (R Z5049 u78 78) u124 124),(R Z6858 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7728 u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1995 7),Z3469,(R (R Z5492 u91 91) u124 124)⟩,⟨Z654,(R u62 Z2358 62),Z3866,(R Z6068 u31 31)⟩,⟨(R u7 Z1139 7),(R u56 Z2671 56),(R Z4686 u124 124),(R Z6640 u108 108)⟩,⟨Z1771,(R u121 Z2961 121),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R Z6913 u75 75) u108 108)⟩⟩,⟨⟨⟨Z268,(R Z7823 u108 108),Z268,Z268⟩,(R Z2052 u38 38),Z3613,(R (R Z5594 u96 96) u117 117)⟩,⟨(R u1 Z814 1),Z2432,Z3939,(R Z6236 u80 80)⟩,⟨(R u56 Z1195 56),Z2735,(R (R (R Z4953 u78 78) u91 91) u96 96),(R (R Z6761 u68 68) u75 75)⟩,⟨Z1822,(R (R Z3094 u28 28) u64 64),(R Z5173 u84 84),(R Z7272 u75 75)⟩⟩,⟨⟨(R u71 Z329 71),Z2189,Z3713,(R (R Z5670 u106 106) u124 124)⟩,⟨Z977,(R Z2504 u80 80),(R Z4162 u84 84),Z6404⟩,⟨(R (R Z1495 u89 89) u94 94),(R u63 (R u56 Z2830 56) 63),(R Z4994 u78 78),(R Z6806 u68 68)⟩,⟨Z1838,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5275 u106 106) u124 124),(R Z7499 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7663 u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u102 Z1971 102),Z3375,(R (R Z5452 u91 91) u124 124)⟩,⟨Z605,Z2259,Z3828,(R Z5839 u117 117)⟩,⟨Z1079,Z2635,Z4490,(R Z6576 u31 31)⟩,⟨(R u1 Z1674 1),(R u57 Z2939 57),(R (R Z5069 u84 84) u117 117),(R Z6864 u68 68)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7779 u31 31),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z2010 71),Z3498,(R (R Z5519 u96 96) u124 124)⟩,⟨(R u7 Z714 7),(R u126 Z2377 126),Z3875,(R Z6172 u75 75)⟩,⟨(R u71 Z1158 71),(R u56 Z2678 56),(R (R Z4909 u78 78) u84 84),(R Z6660 u108 108)⟩,⟨Z1790,(R u62 (R u57 Z2971 57) 62),(R Z5133 u84 84),(R (R Z7195 u75 75) u80 80)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7828 u108 108),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z2081 u120 120),Z3619,(R (R (R Z5615 u96 96) u106 106) u124 124)⟩,⟨(R u65 Z849 65),(R Z2451 u127 127),(R (R Z4062 u78 78) u91 91),(R Z6304 u80 80)⟩,⟨(R u56 Z1202 56),(R u62 (R u56 Z2774 56) 62),(R (R Z4958 u78 78) u91 91),(R (R Z6785 u68 68) u80 80)⟩,⟨Z1826,(R u62 Z3191 62),(R (R Z5181 u84 84) u124 124),(R (R Z7283 u75 75) u108 108)⟩⟩,⟨⟨(R u71 Z333 71),Z2207,Z3759,(R (R Z5703 u117 117) u124 124)⟩,⟨Z986,(R u57 Z2518 57),(R Z4322 u91 91),Z6428⟩,⟨(R u62 Z1510 62),(R u63 Z2839 63),(R (R (R Z5017 u78 78) u106 106) u117 117),(R Z6813 u68 68)⟩,⟨(R (R Z1870 u68 68) u108 108),Z3318,(R (R Z5308 u117 117) u124 124),(R (R Z7557 u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7708 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1977,Z3388,(R (R Z5467 u91 91) u106 106)⟩,⟨Z618,(R Z2320 u61 61),Z3854,(R (R Z5996 u31 31) u68 68)⟩,⟨Z1105,Z2647,(R (R Z4582 u106 106) u124 124),(R Z6592 u31 31)⟩,⟨(R u65 Z1698 65),(R u57 Z2946 57),(R (R Z5096 u84 84) u91 91),(R (R Z6870 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7799 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z2018 71),Z3519,Z5559⟩,⟨(R u71 Z745 71),Z2402,Z3879,(R Z6188 u75 75)⟩,⟨(R u71 Z1167 71),(R u56 Z2683 56),(R (R (R Z4917 u78 78) u84 84) u117 117),Z6688⟩,⟨Z1813,(R u57 Z3022 57),(R (R Z5152 u84 84) u106 106),(R Z7216 u75 75)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7844 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z2121 121),Z3645,(R (R Z5634 u96 96) u117 117)⟩,⟨Z926,Z2461,(R (R Z4105 u78 78) u117 117),(R Z6328 u80 80)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R u62 (R u56 Z2787 56) 62),(R (R (R Z4964 u78 78) u91 91) u124 124),(R (R Z6793 u68 68) u82 82)⟩,⟨Z1830,(R u126 Z3195 126),(R (R Z5212 u91 91) u106 106),(R (R Z7398 u80 80) u82 82)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2238 u75 75) u108 108),Z3776,(R Z5768 u106 106)⟩,⟨Z1044,(R u121 Z2547 121),(R (R Z4362 u91 91) u124 124),Z6468⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z2876 u120 120) u127 127),(R (R Z5032 u78 78) u117 117),(R Z6832 u68 68)⟩,⟨(R Z1894 u38 38),Z3326,(R (R Z5431 u91 91) u96 96),Z7586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7615,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u102 Z1951 102),Z3341,(R (R Z5438 u91 91) u96 96)⟩,⟨(R u71 Z370 71),Z2244,Z3801,(R (R (R Z5784 u106 106) u117 117) u124 124)⟩,⟨Z1054,Z2586,(R Z4446 u96 96),Z6504⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R u56 Z2894 56),(R (R Z5043 u78 78) u117 117),(R (R (R Z6852 u31 31) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1990 7),Z3428,(R (R Z5486 u91 91) u124 124)⟩,⟨(R (R Z647 u73 73) u78 78),Z2346,Z3862,(R Z6048 u82 82)⟩,⟨Z1129,Z2664,Z4654,Z6628⟩,⟨(R u102 Z1750 102),(R u121 Z2956 121),(R (R Z5115 u84 84) u96 96),(R (R Z6879 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7810,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z2030,Z3589,(R (R Z5588 u96 96) u106 106)⟩,⟨Z774,(R u63 Z2418 63),Z3884,(R Z6212 u75 75)⟩,⟨(R u71 Z1175 71),(R (R Z2715 u84 84) u120 120),(R (R Z4933 u78 78) u117 117),(R (R Z6756 u68 68) u75 75)⟩,⟨Z1818,(R u121 Z3058 121),(R (R Z5168 u84 84) u117 117),(R (R Z7244 u75 75) u108 108)⟩⟩,⟨⟨(R u71 Z326 71),(R Z2160 u10 10),Z3690,(R (R Z5645 u96 96) u124 124)⟩,⟨Z973,Z2482,(R Z4142 u84 84),(R Z6376 u82 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2825,(R (R Z4984 u78 78) u96 96),(R (R Z6801 u68 68) u82 82)⟩,⟨Z1835,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5243 u96 96) u117 117),(R (R Z7470 u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7628 u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u102 Z1962 102),Z3359,(R Z5447 u91 91)⟩,⟨Z519,Z2253,Z3823,(R Z5826 u124 124)⟩,⟨Z1076,(R (R Z2612 u82 82) u122 122),(R (R Z4462 u96 96) u124 124),Z6528⟩,⟨(R u1 Z1663 1),(R (R u56 Z2904 56) u64 64),(R (R (R Z5052 u78 78) u117 117) u124 124),(R (R Z6859 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7769 u31 31),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1996 7),Z3470,(R (R Z5495 u91 91) u117 117)⟩,⟨Z705,(R u62 Z2360 62),Z3868,Z6076⟩,⟨(R u7 Z1141 7),(R u56 Z2672 56),(R Z4702 u124 124),Z6644⟩,⟨Z1773,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R (R Z5125 u84 84) u96 96) u124 124),Z7009⟩⟩,⟨⟨⟨(R Z269 u38 38),Z7824,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u102 Z2058 102),Z3615,(R (R Z5596 u96 96) u124 124)⟩,⟨(R u1 Z817 1),Z2434,Z3947,Z6248⟩,⟨(R u56 Z1197 56),(R Z2740 u61 61),(R (R Z4954 u78 78) u91 91),(R (R (R Z6779 u68 68) u80 80) u82 82)⟩,⟨Z1823,(R (R Z3097 u28 28) u64 64),(R (R Z5176 u84 84) u124 124),(R Z7273 u75 75)⟩⟩,⟨⟨(R u71 Z330 71),Z2194,Z3732,(R Z5676 u117 117)⟩,⟨Z980,(R (R Z2505 u80 80) u108 108),(R Z4170 u84 84),Z6408⟩,⟨(R (R Z1496 u89 89) u94 94),(R u63 (R u56 Z2833 56) 63),(R (R Z4998 u78 78) u117 117),(R Z6807 u68 68)⟩,⟨Z1845,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z5288 u117 117),(R Z7520 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7698 u31 31),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u102 Z1974 102),Z3382,(R (R Z5464 u91 91) u106 106)⟩,⟨Z606,(R Z2267 u12 12),Z3829,(R Z5855 u124 124)⟩,⟨Z1081,Z2642,(R Z4506 u124 124),(R Z6580 u31 31)⟩,⟨(R u1 Z1675 1),(R u57 Z2940 57),(R (R Z5071 u84 84) u124 124),(R (R Z6865 u68 68) u108 108)⟩⟩,⟨⟨⟨Z164,(R (R Z7787 u31 31) u108 108),Z164,Z164⟩,(R u71 Z2012 71),Z3501,(R Z5528 u117 117)⟩,⟨(R u7 Z716 7),(R u126 (R u102 Z2382 102) 126),Z3876,(R (R Z6176 u75 75) u80 80)⟩,⟨(R u71 Z1161 71),(R u56 Z2679 56),(R (R (R Z4911 u78 78) u84 84) u106 106),Z6664⟩,⟨Z1791,(R u63 (R u57 Z3019 57) 63),(R (R Z5136 u84 84) u124 124),(R (R (R Z7198 u75 75) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7829 u108 108),(R u7 Z316 7),(R u7 Z316 7)⟩,Z2083,Z3620,(R (R Z5621 u96 96) u117 117)⟩,⟨(R (R Z859 u82 82) u89 89),(R Z2453 u127 127),(R (R Z4082 u78 78) u106 106),(R Z6308 u80 80)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R u62 Z2777 62),(R (R Z4959 u78 78) u91 91),(R (R Z6786 u68 68) u80 80)⟩,⟨Z1827,(R u62 Z3192 62),(R (R Z5185 u84 84) u124 124),(R (R Z7287 u75 75) u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z2226,Z3760,(R (R Z5757 u106 106) u117 117)⟩,⟨Z989,(R u121 Z2535 121),(R (R Z4330 u91 91) u106 106),(R Z6436 u108 108)⟩,⟨(R u62 Z1515 62),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z5019 u78 78) u106 106) u124 124),(R (R Z6814 u68 68) u108 108)⟩,⟨Z1871,Z3319,(R (R Z5418 u91 91) u96 96),(R (R Z7561 u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7710,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1981 7),Z3390,(R (R Z5468 u91 91) u106 106)⟩,⟨Z620,Z2332,Z3858,(R Z6001 u68 68)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2658,Z4594,(R Z6596 u31 31)⟩,⟨(R u65 Z1704 65),(R u57 Z2947 57),(R (R Z5097 u84 84) u91 91),(R (R Z6874 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7800,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z2019 71),Z3521,(R Z5562 u117 117)⟩,⟨(R u71 Z746 71),(R u63 Z2404 63),Z3880,(R Z6192 u75 75)⟩,⟨(R u71 Z1169 71),(R u56 Z2684 56),(R (R (R Z4919 u78 78) u84 84) u124 124),Z6708⟩,⟨Z1814,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5153 u84 84) u106 106) u117 117),(R Z7220 u75 75)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7845 u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z2123 121),Z3649,(R (R Z5636 u96 96) u124 124)⟩,⟨Z938,Z2463,(R (R Z4107 u78 78) u117 117),(R Z6332 u80 80)⟩,⟨(R u57 Z1248 57),(R u62 Z2790 62),(R (R Z4975 u78 78) u117 117),(R (R Z6794 u68 68) u82 82)⟩,⟨Z1831,(R u126 Z3197 126),(R Z5215 u91 91),(R (R Z7400 u80 80) u82 82)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2239 u75 75) u108 108),Z3778,(R (R Z5770 u106 106) u117 117)⟩,⟨Z1046,(R u121 Z2548 121),(R Z4422 u96 96),Z6472⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z5034 u78 78) u124 124),(R Z6834 u68 68)⟩,⟨(R Z1895 u38 38),Z3328,(R (R (R Z5433 u91 91) u96 96) u106 106),Z7605⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7616,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u102 Z1953 102),Z3351,(R (R (R Z5439 u91 91) u96 96) u117 117)⟩,⟨(R u1 Z398 1),Z2245,Z3803,(R Z5792 u117 117)⟩,⟨(R Z1072 u117 117),(R Z2607 u122 122),(R Z4450 u96 96),Z6508⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R u56 Z2899 56) u64 64),(R (R Z5045 u78 78) u124 124),(R Z6856 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7723 u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1992 7),Z3443,(R Z5488 u91 91)⟩,⟨(R (R Z650 u73 73) u78 78),Z2348,Z3863,Z6052⟩,⟨(R u7 Z1132 7),Z2665,(R Z4658 u117 117),Z6632⟩,⟨(R (R Z1762 u66 66) u106 106),(R u121 Z2958 121),(R (R Z5119 u84 84) u96 96),(R (R Z6880 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7812 u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u56 Z2036 56),Z3591,(R Z5591 u96 96)⟩,⟨(R Z780 u12 12),(R u63 Z2420 63),Z3886,(R Z6224 u75 75)⟩,⟨Z1182,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z4935 u78 78) u124 124),(R (R Z6757 u68 68) u75 75)⟩,⟨Z1819,(R Z3092 u64 64),(R (R Z5170 u84 84) u124 124),(R Z7265 u75 75)⟩⟩,⟨⟨(R u71 Z327 71),(R Z2161 u10 10),Z3708,(R (R (R Z5648 u96 96) u117 117) u124 124)⟩,⟨Z974,Z2488,(R (R Z4150 u84 84) u106 106),(R Z6380 u82 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u56 Z2826 56),(R (R (R Z4987 u78 78) u96 96) u117 117),(R (R (R Z6802 u68 68) u82 82) u108 108)⟩,⟨Z1836,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5245 u96 96) u124 124),(R (R Z7483 u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7629 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u102 Z1963 102),Z3372,(R Z5448 u91 91)⟩,⟨Z599,Z2254,Z3826,(R Z5828 u117 117)⟩,⟨Z1077,Z2613,Z4478,Z6529⟩,⟨(R u1 Z1666 1),(R u57 Z2933 57),(R Z5061 u84 84),(R Z6860 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7777 u31 31),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1997 7),Z3471,(R (R (R Z5504 u91 91) u117 117) u124 124)⟩,⟨(R u7 Z707 7),(R u62 Z2364 62),Z3873,Z6080⟩,⟨(R u7 Z1145 7),(R u56 Z2673 56),(R (R Z4713 u117 117) u124 124),Z6652⟩,⟨Z1787,(R u62 (R u57 Z2966 57) 62),(R (R Z5128 u84 84) u106 106),(R Z7012 u108 108)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z7825,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u102 Z2067 102),Z3616,(R (R Z5610 u96 96) u106 106)⟩,⟨(R u1 Z823 1),(R Z2448 u127 127),(R Z3967 u124 124),(R Z6260 u31 31)⟩,⟨(R u56 Z1200 56),(R Z2741 u61 61),(R (R (R Z4956 u78 78) u91 91) u106 106),(R (R Z6780 u68 68) u80 80)⟩,⟨Z1824,(R u126 (R u121 Z3156 121) 126),(R Z5178 u84 84),(R (R Z7274 u75 75) u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z2196,Z3735,(R Z5694 u117 117)⟩,⟨Z982,(R (R Z2506 u80 80) u108 108),(R (R Z4182 u84 84) u124 124),(R Z6416 u31 31)⟩,⟨(R (R Z1498 u89 89) u94 94),(R u63 (R u56 Z2834 56) 63),(R (R Z5000 u78 78) u124 124),(R Z6810 u68 68)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z5299 u117 117),(R Z7547 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7701 u31 31) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u102 Z1975 102),Z3384,(R (R Z5465 u91 91) u106 106)⟩,⟨Z609,Z2295,Z3830,(R (R Z5858 u117 117) u124 124)⟩,⟨Z1087,Z2645,(R Z4554 u106 106),(R Z6584 u31 31)⟩,⟨(R u65 Z1689 65),(R u57 Z2941 57),(R (R (R Z5092 u84 84) u91 91) u106 106),(R Z6866 u68 68)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z7797,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u71 Z2013 71),Z3503,(R (R Z5547 u106 106) u117 117)⟩,⟨(R u7 Z720 7),(R u126 (R u102 Z2388 102) 126),Z3877,(R (R Z6180 u75 75) u82 82)⟩,⟨(R u71 Z1163 71),Z2680,(R (R Z4914 u78 78) u84 84),Z6672⟩,⟨Z1797,(R u57 Z3020 57),(R (R Z5150 u84 84) u106 106),(R (R Z7208 u75 75) u82 82)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7832,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u57 Z2086 57),Z3642,(R (R Z5628 u96 96) u117 117)⟩,⟨Z877,Z2454,(R Z4086 u78 78),(R (R Z6316 u31 31) u80 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 Z2781 62),(R (R Z4960 u78 78) u91 91),(R (R Z6788 u68 68) u80 80)⟩,⟨Z1828,(R u62 Z3193 62),(R (R (R Z5188 u84 84) u117 117) u124 124),(R (R Z7288 u75 75) u108 108)⟩⟩,⟨⟨(R u7 Z336 7),Z2232,Z3762,(R (R Z5759 u106 106) u124 124)⟩,⟨Z1023,(R u121 Z2541 121),(R Z4334 u91 91),Z6452⟩,⟨(R u62 Z1516 62),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5025 u78 78) u117 117),(R Z6816 u68 68)⟩,⟨Z1885,Z3321,(R (R Z5427 u91 91) u117 117),Z7581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7713,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1984 7),Z3422,(R (R (R Z5469 u91 91) u106 106) u117 117)⟩,⟨Z621,Z2336,Z3859,(R (R Z6013 u68 68) u108 108)⟩,⟨(R Z1126 u94 94),Z2661,(R Z4614 u124 124),(R Z6600 u31 31)⟩,⟨Z1712,(R (R u57 Z2948 57) u61 61),(R (R (R Z5098 u84 84) u91 91) u117 117),(R Z6875 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7802,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z2021 71),Z3522,(R Z5577 u117 117)⟩,⟨(R u71 Z751 71),(R u63 Z2407 63),Z3881,(R (R Z6200 u31 31) u75 75)⟩,⟨(R u71 Z1171 71),(R u56 Z2685 56),(R (R Z4922 u78 78) u91 91),(R Z6723 u68 68)⟩,⟨Z1815,(R u63 (R u57 Z3030 57) 63),(R (R (R Z5155 u84 84) u106 106) u124 124),(R (R Z7223 u75 75) u108 108)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7848,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z2126 121),Z3651,(R (R Z5639 u96 96) u117 117)⟩,⟨Z940,Z2472,(R (R Z4114 u78 78) u124 124),(R Z6348 u80 80)⟩,⟨Z1355,(R u126 (R u102 Z2815 102) 126),(R (R Z4977 u78 78) u124 124),(R (R Z6795 u68 68) u82 82)⟩,⟨Z1832,(R u126 Z3198 126),(R (R Z5218 u91 91) u117 117),(R Z7412 u80 80)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2240 u75 75) u108 108),Z3780,(R (R Z5772 u106 106) u124 124)⟩,⟨Z1047,Z2560,(R (R Z4430 u96 96) u106 106),Z6476⟩,⟨(R (R Z1603 u96 96) u127 127),(R u56 Z2881 56),(R Z5036 u78 78),(R (R Z6835 u68 68) u108 108)⟩,⟨Z1897,Z3333,(R (R Z5434 u91 91) u96 96),(R Z7608 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7623 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u102 Z1954 102),Z3353,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨(R Z514 u12 12),Z2248,Z3805,(R (R Z5812 u117 117) u124 124)⟩,⟨(R Z1073 u117 117),(R (R Z2608 u82 82) u122 122),(R (R Z4454 u96 96) u117 117),Z6512⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R u56 Z2900 56) u64 64),(R (R Z5047 u78 78) u117 117),(R Z6857 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7727 u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1993 7),Z3445,(R Z5489 u91 91)⟩,⟨(R Z651 u73 73),(R u62 Z2354 62),Z3864,Z6056⟩,⟨(R u7 Z1135 7),Z2666,(R Z4666 u124 124),Z6636⟩,⟨Z1765,(R u121 Z2959 121),(R (R Z5121 u84 84) u96 96),(R Z6883 u68 68)⟩⟩,⟨⟨⟨Z247,(R Z7813 u108 108),Z247,Z247⟩,(R u56 Z2047 56),Z3596,(R Z5592 u96 96)⟩,⟨Z811,Z2428,(R Z3923 u96 96),(R Z6232 u75 75)⟩,⟨Z1193,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z4952 u78 78) u91 91),(R (R (R Z6760 u68 68) u75 75) u108 108)⟩,⟨Z1820,(R (R Z3093 u28 28) u64 64),(R Z5172 u84 84),(R (R Z7268 u75 75) u108 108)⟩⟩,⟨⟨(R u71 Z328 71),(R Z2162 u10 10),Z3710,(R (R Z5668 u106 106) u117 117)⟩,⟨Z976,(R (R Z2502 u80 80) u108 108),(R Z4154 u84 84),(R Z6400 u82 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u63 (R u56 Z2827 56) 63),(R (R (R Z4989 u78 78) u96 96) u124 124),(R (R Z6804 u68 68) u82 82)⟩,⟨Z1837,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5254 u117 117),(R Z7490 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7660,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u102 Z1966 102),Z3373,(R (R Z5450 u91 91) u117 117)⟩,⟨Z603,Z2256,Z3827,(R (R Z5833 u117 117) u124 124)⟩,⟨Z1078,Z2632,Z4486,(R Z6572 u31 31)⟩,⟨(R u1 Z1672 1),(R u57 Z2935 57),(R Z5065 u84 84),(R Z6861 u68 68)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z7778 u31 31) u108 108),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u71 Z2007 71),Z3488,(R (R Z5517 u96 96) u117 117)⟩,⟨(R u7 Z710 7),(R u62 Z2367 62),Z3874,Z6100⟩,⟨(R u7 Z1148 7),(R u56 Z2677 56),(R (R (R Z4906 u78 78) u84 84) u91 91),Z6656⟩,⟨Z1788,(R u62 (R u57 Z2970 57) 62),(R Z5132 u84 84),(R Z7031 u108 108)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z7827 u108 108),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,(R u102 Z2071 102),Z3617,(R (R (R Z5613 u96 96) u106 106) u117 117)⟩,⟨(R u1 Z828 1),(R Z2450 u127 127),(R (R Z4050 u78 78) u84 84),(R Z6300 u80 80)⟩,⟨(R u56 Z1201 56),Z2772,(R (R Z4957 u78 78) u91 91),(R (R Z6782 u68 68) u80 80)⟩,⟨Z1825,(R u126 (R u121 Z3157 121) 126),(R (R Z5179 u84 84) u117 117),(R Z7275 u75 75)⟩⟩,⟨⟨(R u71 Z332 71),Z2198,Z3756,(R Z5696 u124 124)⟩,⟨Z983,(R u57 Z2512 57),Z4218,Z6420⟩,⟨(R u62 Z1504 62),(R u63 Z2836 63),(R (R Z5015 u78 78) u106 106),(R Z6811 u68 68)⟩,⟨(R (R Z1869 u68 68) u108 108),Z3317,(R Z5305 u124 124),(R (R Z7548 u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z7705,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u102 Z1976 102),Z3385,(R (R Z5466 u91 91) u106 106)⟩,⟨Z615,Z2310,Z3833,(R (R Z5864 u117 117) u124 124)⟩,⟨Z1088,Z2646,(R Z4562 u106 106),(R (R Z6588 u31 31) u108 108)⟩,⟨(R u65 Z1692 65),(R u57 Z2945 57),(R (R Z5094 u84 84) u91 91),(R Z6867 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7798,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z2016 71),Z3505,(R (R Z5549 u106 106) u124 124)⟩,⟨(R u7 Z723 7),Z2401,Z3878,(R Z6184 u75 75)⟩,⟨(R u71 Z1165 71),Z2681,(R (R Z4915 u78 78) u84 84),Z6680⟩,⟨Z1799,(R u57 Z3021 57),(R (R Z5151 u84 84) u106 106),(R (R (R Z7211 u75 75) u82 82) u108 108)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7843 u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z2089 57),Z3644,(R (R Z5630 u96 96) u124 124)⟩,⟨(R Z885 u26 26),Z2459,(R Z4102 u78 78),(R Z6324 u80 80)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R u62 (R u56 Z2783 56) 62),(R (R (R Z4962 u78 78) u91 91) u117 117),(R (R (R Z6789 u68 68) u80 80) u108 108)⟩,⟨Z1829,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5209 u91 91) u96 96),(R (R Z7289 u75 75) u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2237 u75 75) u108 108),Z3763,(R (R Z5766 u106 106) u124 124)⟩,⟨Z1038,(R u121 Z2542 121),(R Z4350 u91 91),(R Z6460 u31 31)⟩,⟨(R u62 Z1520 62),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5027 u78 78) u124 124),(R Z6831 u68 68)⟩,⟨(R Z1893 u38 38),Z3322,(R (R Z5429 u91 91) u124 124),(R Z7584 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7714 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1986 7),Z3425,(R (R (R Z5471 u91 91) u106 106) u124 124)⟩,⟨Z641,Z2342,Z3860,(R Z6036 u75 75)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2662,(R Z4636 u117 117),Z6604⟩,⟨Z1726,(R u121 Z2954 121),(R (R (R Z5100 u84 84) u91 91) u124 124),(R Z6876 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7804 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z2022 71),Z3572,(R Z5579 u124 124)⟩,⟨(R (R Z754 u75 75) u80 80),(R u63 Z2415 63),Z3882,(R Z6204 u75 75)⟩,⟨(R u71 Z1172 71),Z2695,(R Z4925 u78 78),(R Z6724 u68 68)⟩,⟨Z1816,(R u63 (R u57 Z3031 57) 63),(R Z5159 u84 84),(R (R Z7239 u31 31) u75 75)⟩⟩,⟨⟨(R u71 Z324 71),Z2157,Z3663,(R (R Z5641 u96 96) u124 124)⟩,⟨(R Z966 u84 84),(R Z2477 u64 64),(R Z4122 u84 84),(R Z6352 u82 82)⟩,⟨Z1361,(R u126 Z2816 126),(R (R Z4979 u78 78) u96 96),(R (R Z6798 u68 68) u82 82)⟩,⟨Z1833,(R u126 Z3201 126),(R Z5235 u96 96),(R Z7461 u80 80)⟩⟩,⟨⟨(R u7 Z343 7),(R Z2241 u75 75),Z3787,(R (R Z5777 u106 106) u124 124)⟩,⟨Z1049,Z2581,(R Z4434 u96 96),Z6492⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R u56 Z2882 56),(R (R Z5038 u78 78) u117 117),(R Z6836 u68 68)⟩,⟨(R u102 Z1902 102),Z3335,(R (R Z5436 u91 91) u96 96),Z7613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13887 ok13887)
