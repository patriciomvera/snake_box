import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17142 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634058110177997701172) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 855785094605422618) (lf 123705863938201) (lf 123705863938201)) (lf 14295867589) (lf 3195157)) (node (node (lf 1663115) (lf 835656) (lf 1663115) (lf 1663115)) (lf 90067113590792198824411146) (lf 62127843434573) (lf 3260743)) (node (node (lf 14161207443) (lf 792708309060026376) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 1144037465621479582) (lf 85769960259591)) (node (node (lf 50031738724379) (lf 8781316788803793485836) (lf 50031738724379) (lf 50031738724379)) (lf 1532061) (lf 811091) (lf 83570937692184))) (node (node (node (lf 1335431) (lf 128655075131446) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1071957877390688292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4899528713) (lf 3178785)) (node (node (lf 253969) (lf 139646433361992) (lf 253969) (lf 253969)) (lf 26941055131661) (lf 14698569923) (lf 3473755)) (node (node (lf 117110136283283) (lf 6493884492663606050824) (lf 117110136283283) (lf 117110136283283)) (lf 12148170917) (lf 1859747) (lf 102263910498362)) (node (node (lf 18143888187405) (lf 7305658327697637818380) (lf 18143888187405) (lf 18143888187405)) (lf 69823216705591) (lf 8121147495) (lf 9371810766343270563868))) (node (node (node (lf 10000343173) (lf 12483084346) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 891820490707484740) (lf 1368103) (lf 1368103)) (lf 129207314800843) (lf 3309867)) (node (node (lf 1433735) (lf 14228062292) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 5704851481) (lf 3482023)) (node (node (lf 10256632915856673923078) (lf 6272631650169745866760) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 135802505322663) (lf 131407411962027) (lf 983051)) (node (node (lf 6375612447) (lf 828747003763834900) (lf 6375612447) (lf 6375612447)) (lf 9371806279240076607646) (lf 140204310257855) (lf 7822257251347178405932))) (node (node (node (lf 1368199) (lf 954868682172563520) (lf 1368199) (lf 1368199)) (lf 1368201) (lf 13758922892) (lf 3440955)) (node (node (lf 10805715085) (lf 15033368672) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 120410684874907) (lf 3359103)) (node (node (lf 18143619751945) (lf 891787498379329544) (lf 18143619751945) (lf 18143619751945)) (lf 864792845495992472) (lf 139654017663182) (lf 837753101628162072)) (node (node (lf 14966841503) (lf 7305631311597431685142) (lf 14966841503) (lf 14966841503)) (lf 5033746499) (lf 3178761) (lf 94566053888044)))) (node (node (node (node (lf 286731) (lf 1144013269855305780) (lf 286731) (lf 286731)) (node (lf 123708011454617) (lf 7305658338692754096160) (lf 123708011454617) (lf 123708011454617)) (lf 954875284410613892) (lf 3227927)) (node (node (lf 42333143932933) (lf 17046683720) (lf 42333143932933) (lf 42333143932933)) (lf 129204361732267) (lf 62128917192781) (lf 3195211)) (node (node (lf 1220629) (lf 76973666336780) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 1843297) (lf 1008900883591462956)) (node (node (lf 102814874558611) (lf 6493929530858903093260) (lf 102814874558611) (lf 102814874558611)) (lf 1482925) (lf 2023651) (lf 6863008536317934354460))) (node (node (node (lf 1335443) (lf 1144014369366786102) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1071957877524906022) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5436416009) (lf 3195173)) (node (node (lf 385031) (lf 1008918473562914892) (lf 385031) (lf 385031)) (lf 1351106279510458380) (lf 5704818709) (lf 3514795)) (node (node (lf 117110136316053) (lf 828743704423596040) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 1859749) (lf 1138760)) (node (node (lf 88521223397525) (lf 855785093665898508) (lf 88521223397525) (lf 88521223397525)) (lf 106115691372719) (lf 7986798647) (lf 954848890963263516))) (node (node (node (lf 13221601413) (lf 102262635282490) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 8781532989073698357310) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8634058124478226456714) (lf 3211569)) (node (node (lf 1695919) (lf 116555749572692) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 8120967193) (lf 3408249)) (node (node (lf 6715326495144419672198) (lf 6494019600652427411464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651925142) (lf 130857655943338) (lf 9329115238)) (node (node (lf 4228112407) (lf 828750302298767380) (lf 4228112407) (lf 4228112407)) (lf 175926223028256) (lf 140204243140798) (lf 11543314476))) (node (node (node (lf 9740205138888510980100) (lf 1008911877701107776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1515685) (lf 7449747535) (lf 3244351)) (node (node (lf 11879587985) (lf 15704457322) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 120410617757850) (lf 3506559)) (node (node (lf 88520954929289) (lf 5903624713299868942348) (lf 88520954929289) (lf 88520954929289)) (lf 1414164371814629402) (lf 139654017433774) (lf 1053925882802536472)) (node (node (lf 53330676293661) (lf 6494019608349008805910) (lf 53330676293661) (lf 53330676293661)) (lf 15235326147) (lf 3293449) (lf 819754096281436212)))) (node (node (node (node (lf 548899) (lf 864791188845625398) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 7453277327278972731424) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12027736546106405347334) (lf 3162395)) (node (node (lf 81000834017446539126980612) (lf 128649974825032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 129205167022243) (lf 101553901350691461298454544) (lf 3490125)) (node (node (lf 46732801155093) (lf 891800695001890848) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 15101313184) (lf 12214951990)) (node (node (lf 8043492070650799079562) (lf 6272586616372495335436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1564735) (lf 1859763) (lf 9371765730346996776988))) (node (node (node (lf 872488965) (lf 7822284280641524072506) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 8781505956480817807402) (lf 11611185315) (lf 11611185315)) (lf 99740291179273090748661770) (lf 3227943)) (node (node (lf 1187975) (lf 112158239932492) (lf 1187975) (lf 1187975)) (lf 97318390292621) (lf 14295908500) (lf 3391851)) (node (node (lf 7822122132367603810436) (lf 828744803935240200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512784544503578662) (lf 13208400242012121219110) (lf 112159515148364)) (node (node (lf 10537361549) (lf 891789697402585100) (lf 10537361549) (lf 10537361549)) (lf 140200551866551) (lf 3113076) (lf 1008892086491807772))) (node (node (node (lf 7231862348606289805445) (lf 12885491776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 44535388921925) (lf 3424565)) (node (node (lf 3288473613) (lf 9371999948313946046548) (lf 3288473613) (lf 3288473613)) (lf 11879702695) (lf 52232909840411) (lf 3219847)) (node (node (lf 819742003734659206) (lf 882806691161735176) (lf 819742003734659206) (lf 819742003734659206)) (lf 12416639157) (lf 69826572574827) (lf 85772107743256)) (node (node (lf 10805829783) (lf 828755799856988180) (lf 10805829783) (lf 10805829783)) (lf 12953575601) (lf 3195139) (lf 116559775957036))) (node (node (node (lf 684626317392527492) (lf 1144019866925072448) (lf 684626317392527492) (lf 684626317392527492)) (lf 1450121) (lf 7449731143) (lf 3375425)) (node (node (lf 1812111379) (lf 1053962167626055770) (lf 1812111379) (lf 1812111379)) (lf 11216124835161333678096) (lf 12913288357382577569822) (lf 10201686040)) (node (node (lf 101715631349909) (lf 6493920523659648335884) (lf 101715631349909) (lf 101715631349909)) (lf 12550758555) (lf 202317723713584) (lf 116558433779736)) (node (node (lf 87046201075363972919787536) (lf 891795194960723990) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14161633475) (lf 3244301) (lf 918833288083767348)))) (node (node (node (node (lf 1204357) (lf 918834387595395126) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 7305766425083811184672) (lf 2886000675) (lf 2886000675)) (lf 13826056326) (lf 3375389)) (node (node (lf 6346382602072256233604) (lf 128650377510984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8633913990596238000266) (lf 6107586579) (lf 3490133)) (node (node (lf 83418980732527781374738436) (lf 1071961172771455038) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387172460461703188) (lf 1859683) (lf 12483354682)) (node (node (lf 1286173) (lf 6272613637970259607564) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 958549) (lf 837755300651417628))) (node (node (node (lf 1409392645) (lf 1144016568389795898) (lf 1409392645) (lf 1409392645)) (node (lf 1482917) (lf 8781505959779352690736) (lf 1482917) (lf 1482917)) (lf 129206509478091) (lf 3162411)) (node (node (lf 1302667) (lf 123159530176596) (lf 1302667) (lf 1302667)) (lf 792728653582860428) (lf 6510256201) (lf 3285391)) (node (node (lf 1237015) (lf 693629114774667272) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 1630363545429098538) (lf 835595)) (node (node (lf 1302559) (lf 6051225691885624573972) (lf 1302559) (lf 1302559)) (lf 9371810785588751548590) (lf 1720444884563640382) (lf 1144000075715706908))) (node (node (node (lf 319495) (lf 116561118134336) (lf 319495) (lf 319495)) (lf 1368229) (lf 112713566560397) (lf 3359031)) (node (node (lf 5435957257) (lf 14630649946) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 1558297154224209946) (lf 3441021)) (node (node (lf 1677910037) (lf 7305766411889671651336) (lf 1677910037) (lf 1677910037)) (lf 12416639129) (lf 69826438324327) (lf 98966247473176)) (node (node (lf 12819095707) (lf 909808493958610964) (lf 12819095707) (lf 12819095707)) (lf 12953526433) (lf 3416479) (lf 11543707692))) (node (node (node (lf 614411) (lf 112158239719496) (lf 614411) (lf 614411)) (lf 58827026571307) (lf 16040714443) (lf 3522881)) (node (node (lf 12013707411) (lf 139646433427558) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 140202833862815) (lf 85771235688476)) (node (node (lf 828746454143238280) (lf 7305577262904345001996) (lf 828746454143238280) (lf 828746454143238280)) (lf 855786745484361882) (lf 958547) (lf 10201464856)) (node (node (lf 123705863954585) (lf 6493974574551758274586) (lf 123705863954585) (lf 123705863954585)) (lf 46734412161093) (lf 3260687) (lf 128654940913716))))) (node (node (node (node (node (lf 286725) (lf 981883682867068980) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 8781505947684724785178) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289221) (lf 3227925)) (node (node (lf 1155085) (lf 15704342600) (lf 1155085) (lf 1155085)) (lf 90068884478223274941366282) (lf 62127843434569) (lf 3293511)) (node (node (lf 12013756563) (lf 666609718516678668) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 9371954918371161129118) (lf 85771236081692)) (node (node (lf 50031738740763) (lf 5682272791614206427148) (lf 50031738740763) (lf 50031738740763)) (lf 1581237) (lf 811059) (lf 774704905868115996))) (node (node (node (lf 1597575) (lf 12214796342) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8781505953182282924068) (lf 1351717) (lf 1351717)) (lf 5436416069) (lf 3211553)) (node (node (lf 385041) (lf 13691043916) (lf 385041) (lf 385041)) (lf 24741897609229) (lf 14698569875) (lf 3490139)) (node (node (lf 117108525703317) (lf 7305541231908302716936) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 15772442819) (lf 105562445381696)) (node (node (lf 1279039888305635348) (lf 828755799320117260) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 96111964126363120197550110) (lf 8121147447) (lf 10469572636))) (node (node (node (lf 13221568645) (lf 12483231802) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 108863999836230) (lf 56628540203047) (lf 56628540203047)) (lf 129207314768067) (lf 3457325)) (node (node (lf 1695879) (lf 139652204838996) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 8120868889) (lf 3359091)) (node (node (lf 10256632915856606773254) (lf 6493992579054663139336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 135802505322647) (lf 131407411765419) (lf 1138808)) (node (node (lf 2080595991) (lf 7010456383720266088468) (lf 2080595991) (lf 2080595991)) (lf 1581121) (lf 140203773386943) (lf 837764096744439852))) (node (node (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (lf 12416589989) (lf 1695823) (lf 3473723)) (node (node (lf 11879456909) (lf 15704342630) (lf 11879456909) (lf 11879456909)) (lf 1450033) (lf 122060489244874) (lf 3383707)) (node (node (lf 2214797321) (lf 8781541966586139164680) (lf 2214797321) (lf 2214797321)) (lf 1531963) (lf 139654017663150) (lf 864774699392434200)) (node (node (lf 1318945) (lf 6272631657866327261206) (lf 1318945) (lf 1318945)) (lf 13356277955) (lf 3211529) (lf 1053936878858616876)))) (node (node (node (node (lf 548875) (lf 837769591081353270) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 6494019613846566944800) (lf 123708011454609) (lf 123708011454609)) (lf 1630279) (lf 3277079)) (node (node (lf 42334217805837) (lf 123152148201544) (lf 42334217805837) (lf 42334217805837)) (lf 129204227498147) (lf 62128917192777) (lf 3244363)) (node (node (lf 29139004465171) (lf 792714906129793044) (lf 29139004465171) (lf 29139004465171)) (lf 12148170915) (lf 53332689952801) (lf 94566053412871)) (node (node (lf 120407060603027) (lf 7305586270103599759372) (lf 120407060603027) (lf 120407060603027)) (lf 1482909) (lf 2023635) (lf 7084369465202851627036))) (node (node (node (lf 1597587) (lf 100063612108854) (lf 1597587) (lf 1597587)) (node (lf 1315075282931302404) (lf 8781505954281794551846) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1663051) (lf 3227941)) (node (node (lf 647215) (lf 1008918474234003532) (lf 647215) (lf 647215)) (lf 1351106279510409228) (lf 12544308434414017740820) (lf 3424615)) (node (node (lf 117108525670533) (lf 7305577260705321746440) (lf 117108525670533) (lf 117108525670533)) (lf 34638307680295) (lf 1613989) (lf 119856096297032)) (node (node (lf 88521223397517) (lf 1071957875780075532) (lf 88521223397517) (lf 88521223397517)) (lf 106115691372703) (lf 17114783927) (lf 10469818396))) (node (node (node (lf 11074183301) (lf 1053944575440011322) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 891817185193279550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8634058123378647646346) (lf 3244337)) (node (node (lf 7600842271574581133446) (lf 1144030862041202772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 7449468967) (lf 8120770585) (lf 3424633)) (node (node (lf 711652314142883974) (lf 7305676339897124077576) (lf 711652314142883974) (lf 711652314142883974)) (lf 9076626847213796245654) (lf 129207784521898) (lf 128652189565034)) (node (node (lf 6375596055) (lf 7010483405318030360596) (lf 6375596055) (lf 6375596055)) (lf 1441187619047604256) (lf 140203706269886) (lf 94565516771372))) (node (node (node (lf 9740205143287027277830) (lf 105561170165824) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1351817) (lf 5302214727) (lf 3277119)) (node (node (lf 792721505079361672) (lf 983152) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446929) (lf 999919527894007962) (lf 3539327)) (node (node (lf 101715631349911) (lf 6051198665889813790732) (lf 101715631349911) (lf 101715631349911)) (lf 1414162721943142426) (lf 1144045712696787118) (lf 83570937364504)) (node (node (lf 53330676293657) (lf 7305676347593705472022) (lf 53330676293657) (lf 53330676293657)) (lf 13624729795) (lf 3326217) (lf 837768494790950964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791192066850870) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 8781442900588476366880) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12027736546106338197510) (lf 3195163)) (node (node (lf 81000834017453136196747268) (lf 7517028424) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 6862972516324592599178) (lf 1728595) (lf 3244369)) (node (node (lf 29139004465157) (lf 1071950177655177258) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 15101313184) (lf 100063611633671)) (node (node (lf 8043618172539944263818) (lf 828747003226963980) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738356244535) (lf 1728691) (lf 7084387479601361141788))) (node (node (node (lf 1409359877) (lf 864793391090106426) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 855785096081817648) (lf 12148056227) (lf 12148056227)) (lf 99740291233317385788735498) (lf 3260711)) (node (node (lf 1302673) (lf 1053954471044661324) (lf 1302673) (lf 1302673)) (lf 11611234445) (lf 117112082825364) (lf 3441003)) (node (node (lf 7822230220957885309074) (lf 7305586267904576503816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437512784544503578646) (lf 1925227) (lf 14228185172)) (node (node (lf 88521223348365) (lf 5682272796012252938260) (lf 88521223348365) (lf 88521223348365)) (lf 140200551833775) (lf 2089087) (lf 85769960865820))) (node (node (node (lf 1105927) (lf 105561169920064) (lf 1105927) (lf 1105927)) (lf 100617059360931) (lf 42336231399437) (lf 3473717)) (node (node (lf 5435957261) (lf 116556286525524) (lf 5435957261) (lf 5435957261)) (lf 12819243183) (lf 50033349713947) (lf 3375485)) (node (node (lf 1253401) (lf 891813890416492552) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 69826572574823) (lf 702645112806801432)) (node (node (lf 12819112095) (lf 828759098391920660) (lf 12819112095) (lf 12819112095)) (lf 106115691389105) (lf 3227907) (lf 954857685848326188))) (node (node (node (lf 106507) (lf 13690830920) (lf 106507) (lf 106507)) (lf 1515657) (lf 7449862223) (lf 3408193)) (node (node (lf 1812127763) (lf 123153356292192) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 123710025195727) (lf 1008889888475185176)) (node (node (lf 6789122479188201341064) (lf 828743704692031500) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911276715) (lf 1657386792661942320) (lf 8265096191712208519192)) (node (node (lf 88521357631641) (lf 6051252716781923729434) (lf 88521357631641) (lf 88521357631641)) (lf 15235375299) (lf 3162383) (lf 954862085102796852)))) (node (node (node (node (lf 1335429) (lf 8043735279319965663286) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 7305793446681575456800) (lf 11476983971) (lf 11476983971)) (lf 4899528773) (lf 3440925)) (node (node (lf 7526974222789667537028) (lf 128650914381896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8633913991695749628042) (lf 14698586323) (lf 3539285)) (node (node (lf 99516071190675) (lf 5460866824533992112136) (lf 99516071190675) (lf 99516071190675)) (lf 11363716796102272647188) (lf 7181492323) (lf 12483387450)) (node (node (lf 18143888236565) (lf 828750301761896460) (lf 18143888236565) (lf 18143888236565)) (lf 35738356211743) (lf 958517) (lf 9371783744745506291740))) (node (node (node (lf 2483134469) (lf 918836586618650682) (lf 2483134469) (lf 2483134469)) (node (lf 1351813) (lf 891809488611885104) (lf 1351813) (lf 1351813)) (lf 120410282221763) (lf 3195179)) (node (node (lf 1433739) (lf 14227914836) (lf 1433739) (lf 1433739)) (lf 1433647) (lf 8120967253) (lf 3309935)) (node (node (lf 30238650343447) (lf 6493974564656153624584) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 1630363545428901930) (lf 1138790)) (node (node (lf 2214846491) (lf 6125012668180596998164) (lf 2214846491) (lf 2214846491)) (lf 9371810785588751548574) (lf 1720444884563509310) (lf 1144000075715772444))) (node (node (node (lf 581639) (lf 954868680964603968) (lf 581639) (lf 581639)) (lf 12416589991) (lf 13758972100) (lf 3424567)) (node (node (lf 5436088337) (lf 14630715482) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 1558295504352788506) (lf 3473789)) (node (node (lf 18143619768329) (lf 7305793433487435923464) (lf 18143619768329) (lf 18143619768329)) (lf 12953526453) (lf 110621361574202983892762670) (lf 810731503863889944)) (node (node (lf 14966579355) (lf 5903651740395191353366) (lf 14966579355) (lf 14966579355)) (lf 12953460897) (lf 3449251) (lf 981879284820557868))) (node (node (node (lf 1155211) (lf 1144026463994478664) (lf 1155211) (lf 1155211)) (lf 58827831877675) (lf 14966972615) (lf 3547567)) (node (node (lf 14161191059) (lf 128650914431082) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 140202699612319) (lf 10470088732)) (node (node (lf 828750302635278472) (lf 7453151215494289850380) (lf 828750302635278472) (lf 828750302635278472)) (lf 1581243) (lf 974947) (lf 10201530392)) (node (node (lf 123708011454623) (lf 828750302701420570) (lf 123708011454623) (lf 123708011454623)) (lf 117111747289283) (lf 3293455) (lf 12080513076))))) (node (node (node (node (node (lf 548869) (lf 1053941276905127988) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 891797393983979546) (lf 106113677861009) (lf 106113677861009)) (lf 13758931077) (lf 3162391)) (node (node (lf 42333143965709) (lf 917576) (lf 42333143965709) (lf 42333143965709)) (lf 90068884532267569981440010) (lf 53331750395977) (lf 3342663)) (node (node (lf 14161240211) (lf 720652914045222924) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 1144037465621381278) (lf 94567328710700)) (node (node (lf 85231410240267290920763402) (lf 6051207673089068548108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1581229) (lf 679987) (lf 810733702350274588))) (node (node (node (lf 1204363) (lf 981884782378696758) (lf 1204363) (lf 1204363)) (node (lf 29140078338083) (lf 891802891542118436) (lf 29140078338083) (lf 29140078338083)) (lf 44535120437257) (lf 3244321)) (node (node (lf 253963) (lf 13691191372) (lf 253963) (lf 253963)) (lf 26941055082509) (lf 981901281160872082) (lf 3318163)) (node (node (lf 99516071190661) (lf 630578719991365640) (lf 99516071190661) (lf 99516071190661)) (lf 12416622741) (lf 15772442787) (lf 112159514787912)) (node (node (lf 1279038238836817932) (lf 7453250294686092181516) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 96114251527134608856825886) (lf 8523800679) (lf 85769960620060))) (node (node (node (lf 10000375941) (lf 139650460008506) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 122058139484240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8043708269824413548682) (lf 3522861)) (node (node (lf 1433759) (lf 1008922872817385556) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 8120967241) (lf 3252619)) (node (node (lf 100615582834835) (lf 7305649318299359805448) (lf 100615582834835) (lf 100615582834835)) (lf 7010591510958326464662) (lf 130857656139978) (lf 17046790270)) (node (node (lf 4228112411) (lf 6272613642368306118676) (lf 4228112411) (lf 4228112411)) (lf 35738356162593) (lf 140204243271902) (lf 7822284272944942678060))) (node (node (node (lf 9739988966106397196292) (lf 12885884992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450149) (lf 5436465227) (lf 3522875)) (node (node (lf 10805715081) (lf 983142) (lf 10805715081) (lf 10805715081)) (lf 62126769446959) (lf 122060489244826) (lf 3408255)) (node (node (lf 88520954929301) (lf 5534689831825006821388) (lf 88520954929301) (lf 88520954929301)) (lf 34638576050203) (lf 131407344681134) (lf 10201137176)) (node (node (lf 35736342732825) (lf 6493992586751244533782) (lf 35736342732825) (lf 35736342732825)) (lf 13624713411) (lf 3227913) (lf 94566053969964)))) (node (node (node (node (lf 286739) (lf 7822257256844736544822) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 7305676353091263610912) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12027628456416746422278) (lf 3293463)) (node (node (lf 80999653353768227677749252) (lf 123153356161096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 129205167038635) (lf 62127843385361) (lf 3342667)) (node (node (lf 29139004497941) (lf 792716005641420822) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 6510223393) (lf 94567329103916)) (node (node (lf 120409073868947) (lf 5903651734897633214476) (lf 120409073868947) (lf 120409073868947)) (lf 1417373) (lf 2023603) (lf 7822239228152575868956))) (node (node (node (lf 1597603) (lf 1144014369366933558) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 891803991053746214) (lf 12148056227) (lf 12148056227)) (lf 58829979623499) (lf 3162407)) (node (node (lf 81605370723245044590002182) (lf 1008918474770874444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 97318390292645) (lf 117112149942421) (lf 3457383)) (node (node (lf 117110136283269) (lf 666607517010395144) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 15168209060) (lf 128652189450312)) (node (node (lf 10805813403) (lf 7305766414088694906892) (lf 10805813403) (lf 10805813403)) (lf 140200686117047) (lf 17047675062) (lf 10469900316))) (node (node (node (lf 13221666949) (lf 102262635364410) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 8781541996272953114686) (lf 11745419427) (lf 11745419427)) (lf 8634058124478159274122) (lf 3309873)) (node (node (lf 1187857) (lf 1053958868554301524) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 1549304248956157976) (lf 3449251)) (node (node (lf 819738705199775878) (lf 7010555456314998652936) (lf 819738705199775878) (lf 819738705199775878)) (lf 9076653869361651826838) (lf 1957999) (lf 9329115248)) (node (node (lf 6375858207) (lf 7305631310497920057364) (lf 6375858207) (lf 6375858207)) (lf 175926222913568) (lf 1148553160883421374) (lf 94566053642284))) (node (node (node (lf 10268778629) (lf 1053947873974894656) (lf 10268778629) (lf 10268778629)) (lf 12416589961) (lf 6375989323) (lf 3309887)) (node (node (lf 1204243) (lf 17046683760) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 1826911) (lf 9060286475)) (node (node (lf 101715094462601) (lf 6124985642184786214924) (lf 101715094462601) (lf 101715094462601)) (lf 12819325099) (lf 62129856716849) (lf 112160387203096)) (node (node (lf 87045020344130017658339344) (lf 7305703369191469744150) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14161600707) (lf 3178765) (lf 864790092555223092)))) (node (node (node (node (lf 1106053) (lf 100063611781174) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 855785095008075808) (lf 2617548835) (lf 2617548835)) (lf 113263053914246) (lf 3244315)) (node (node (lf 112711552868493) (lf 8053899336) (lf 112711552868493) (lf 112711552868493)) (lf 8633859947400709554314) (lf 6107603027) (lf 3342673)) (node (node (lf 46732801187861) (lf 855780694075883568) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 15101313184) (lf 100064887242806)) (node (node (lf 8043618171440365453450) (lf 7010456379322219577356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738356244527) (lf 135255098540210) (lf 837755297430192156))) (node (node (node (lf 2483101701) (lf 12482838586) (lf 2483101701) (lf 2483101701)) (node (lf 1417381) (lf 1071957878195994672) (lf 1417381) (lf 1417381)) (lf 113813212455107) (lf 3309863)) (node (node (lf 1433745) (lf 112158240014412) (lf 1433745) (lf 1433745)) (lf 11879686285) (lf 117112082825364) (lf 3457387)) (node (node (lf 7822230220957683957892) (lf 675614716265152520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107957911) (lf 61030076604459) (lf 14630838362)) (node (node (lf 10805813397) (lf 6493929535256949604372) (lf 10805813397) (lf 10805813397)) (lf 140200551833759) (lf 69826438225983) (lf 1053928082765594652))) (node (node (node (lf 73735) (lf 1144019866924679232) (lf 73735) (lf 73735)) (lf 819750800901554310) (lf 44535388872717) (lf 3506485)) (node (node (lf 2214731785) (lf 1144030862041284692) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 1558297154224275530) (lf 3391869)) (node (node (lf 18143619768341) (lf 101164197216264) (lf 18143619768341) (lf 18143619768341)) (lf 12953526455) (lf 62129856897103) (lf 94568200896536)) (node (node (lf 14966595743) (lf 8781505944386189901844) (lf 14966595743) (lf 14966595743)) (lf 106115691389089) (lf 3252619) (lf 954857687056285740))) (node (node (node (lf 221195) (lf 112157031759944) (lf 221195) (lf 221195)) (lf 828759099600830600) (lf 13893198023) (lf 3440961)) (node (node (lf 10134659219) (lf 128650914381926) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 140202833862875) (lf 1053925885017407512)) (node (node (lf 720660063086346376) (lf 7010429357724455305228) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911276699) (lf 202317723467824) (lf 954846691940007960)) (node (node (lf 123705863954589) (lf 6125039693076896153626) (lf 123705863954589) (lf 123705863954589)) (lf 8338874188302428700867) (lf 3211535) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 954863184614424630) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 882793493264105504) (lf 12013887651) (lf 12013887651)) (lf 5436416071) (lf 3490077)) (node (node (lf 7527046286980976582794) (lf 1144042956669141064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1417261) (lf 14295916739) (lf 3342681)) (node (node (lf 117108257235091) (lf 6051162634893771505672) (lf 117108257235091) (lf 117108257235091)) (lf 1387172460461588500) (lf 1925347) (lf 1053944576715079738)) (node (node (lf 18143888236557) (lf 7010483400919983849484) (lf 18143888236557) (lf 18143888236557)) (lf 69823350956087) (lf 2023543) (lf 864776897878818844))) (node (node (node (lf 2483200005) (lf 116560715481146) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 104465953325118) (lf 11611185285) (lf 11611185285)) (lf 129206375243971) (lf 3244331)) (node (node (lf 1695883) (lf 128657088397396) (lf 1695883) (lf 1695883)) (lf 3288719403) (lf 6510256153) (lf 3408241)) (node (node (lf 84022336846697872777953286) (lf 828750301493461000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135802102669463) (lf 1630361895557480490) (lf 983047)) (node (node (lf 2214846487) (lf 6272586620770541846548) (lf 2214846487) (lf 2214846487)) (lf 9371810785588751483038) (lf 140204310388959) (lf 810742498980167724))) (node (node (node (lf 1122439) (lf 8634031095177303195712) (lf 1122439) (lf 1122439)) (lf 1450151) (lf 13758972044) (lf 3359035)) (node (node (lf 5436219409) (lf 15033221216) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 122610245066955) (lf 3506557)) (node (node (lf 2214797335) (lf 882780299124572168) (lf 2214797335) (lf 2214797335)) (lf 12416622745) (lf 140203773485263) (lf 819738703118647320)) (node (node (lf 12819095703) (lf 6493974572352735019030) (lf 12819095703) (lf 12819095703)) (lf 869299194036617376) (lf 3482023) (lf 1008900882047959084))) (node (node (node (lf 1269899) (lf 14227767368) (lf 1269899) (lf 1269899)) (lf 58827831894059) (lf 16040714439) (lf 3162439)) (node (node (lf 10403111059) (lf 1144042956669255786) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 1144037465621479630) (lf 10470121500)) (node (node (lf 828750302635262088) (lf 666609716033650700) (lf 828750302635262088) (lf 828750302635262088)) (lf 1532085) (lf 974931) (lf 1008889887468552216)) (node (node (lf 88521223381137) (lf 7010483408616565243930) (lf 88521223381137) (lf 88521223381137)) (lf 13758931139) (lf 3326223) (lf 12080578612))))) (node (node (node (node (node (lf 155659) (lf 98964100481076) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 7305649331493499338784) (lf 123705863905425) (lf 123705863905425)) (lf 14295801989) (lf 3211543)) (node (node (lf 42334217707533) (lf 983112) (lf 42334217707533) (lf 42334217707533)) (lf 96218878664867) (lf 62127843418185) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 792710508083281932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 1144036915530023070) (lf 11543863340)) (node (node (lf 85232590957989897410068490) (lf 6272568601973985820684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1581213) (lf 13651122103079349665842) (lf 810733702887145500))) (node (node (node (lf 1597579) (lf 100063612026934) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 7010555472807673069606) (lf 29140078338053) (lf 29140078338053)) (lf 4899512329) (lf 3277089)) (node (node (lf 385035) (lf 981896877006602316) (lf 385035) (lf 385035)) (lf 1351106279510458404) (lf 1744981) (lf 3342687)) (node (node (lf 117108257235077) (lf 6493920521460625080328) (lf 117108257235077) (lf 117108257235077)) (lf 828761849185206420) (lf 1859781) (lf 1105992)) (node (node (lf 1279039888305586188) (lf 7305703363693911605260) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 96114251522628260181950494) (lf 8523800631) (lf 918820093944234012))) (node (node (node (lf 11074117765) (lf 981886981401952314) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 130854232637520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8634004080183119200394) (lf 3178801)) (node (node (lf 1695903) (lf 1053958868151615572) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 6510157849) (lf 3375481)) (node (node (lf 100615985504407) (lf 7305658325498614562824) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651925158) (lf 130857656139946) (lf 119856096542810)) (node (node (lf 6375596059) (lf 6493974571253223391252) (lf 6375596059) (lf 6375596059)) (lf 175926223028272) (lf 140204243271870) (lf 864785694508711980))) (node (node (node (lf 79791760533807327459983364) (lf 981890279936835648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12416491657) (lf 5436465223) (lf 3162431)) (node (node (lf 11879456905) (lf 17046683750) (lf 11879456905) (lf 11879456905)) (lf 62126769446957) (lf 122060489179290) (lf 3473791)) (node (node (lf 84122774184073) (lf 5682263784414951669772) (lf 84122774184073) (lf 84122774184073)) (lf 1414164371814629418) (lf 1144045712696787118) (lf 981868287690866712)) (node (node (lf 53328528777241) (lf 7305649325995941199894) (lf 53328528777241) (lf 53328528777241)) (lf 14161584323) (lf 3260681) (lf 1144008871808794668)))) (node (node (node (node (lf 548883) (lf 837769594302578742) (lf 548883) (lf 548883)) (node (lf 8265006124671624773784) (lf 7305703374689027883040) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 98531217785703672605851654) (lf 3326231)) (node (node (lf 81000833945388945089052676) (lf 1144037459110920264) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 129204361715875) (lf 101553901283135817486237712) (lf 3457357)) (node (node (lf 46731190542357) (lf 792721503199559712) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 1843422) (lf 98965375615028)) (node (node (lf 6862900449933387776138) (lf 6125012663782550487052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 864793395117523100) (lf 1859795) (lf 819740902141902876))) (node (node (node (lf 7158066364012550996100) (lf 864793387868880954) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1071957877793341482) (lf 1351843) (lf 1351843)) (lf 58829979639883) (lf 3211559)) (node (node (lf 1187979) (lf 9371954907919625748556) (lf 1187979) (lf 1187979)) (lf 11879686315) (lf 14295908548) (lf 3359083)) (node (node (lf 6641530511650192507012) (lf 6493929528659879837704) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 65425170161703) (lf 61029808136231) (lf 112158239719431)) (node (node (lf 10537361557) (lf 8781505939988143390732) (lf 10537361557) (lf 10537361557)) (lf 105015911309471) (lf 206716307161204) (lf 10469965852))) (node (node (node (lf 13221798021) (lf 1144016568390189114) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 891820483728162884) (lf 12282290339) (lf 12282290339)) (lf 1679437) (lf 3375413)) (node (node (lf 2214731789) (lf 1053958869091172436) (lf 2214731789) (lf 2214731789)) (lf 11879702699) (lf 1794139) (lf 3187075)) (node (node (lf 819742003801809030) (lf 7305703361494888349704) (lf 819742003801809030) (lf 819742003801809030)) (lf 9076653868811560468630) (lf 62129856929895) (lf 139647305891960)) (node (node (lf 10805829787) (lf 828752501322055700) (lf 10805829787) (lf 10805829787)) (lf 12953575609) (lf 3187075) (lf 918828890037256236))) (node (node (node (lf 10268844169) (lf 105561170247744) (lf 10268844169) (lf 10268844169)) (lf 1515697) (lf 6375989319) (lf 3350935)) (node (node (lf 1543675923) (lf 17046683768) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126800) (lf 69825498701915) (lf 10201653272)) (node (node (lf 88520954912905) (lf 6272559594774731063308) (lf 88520954912905) (lf 88520954912905)) (lf 12819325083) (lf 202317723713616) (lf 918817894920978456)) (node (node (lf 87046200935750735069642768) (lf 891813891356016662) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15235342531) (lf 3195149) (lf 12080185396)))) (node (node (node (node (lf 1138821) (lf 1144014369366540342) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 891813892027105312) (lf 2885984291) (lf 2885984291)) (lf 13356253318) (lf 3277083)) (node (node (lf 112711552966797) (lf 139646433280072) (lf 112711552966797) (lf 112711552966797)) (lf 8633913991695816810634) (lf 6107586627) (lf 3424597)) (node (node (lf 83417800140907063963435012) (lf 130854232694894) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387172460461703204) (lf 1843360) (lf 102263910105146)) (node (node (lf 8043618172539877081226) (lf 7305604284502109274124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 69823350956091) (lf 991349) (lf 837755300114546716))) (node (node (node (lf 4630585349) (lf 102262635036730) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 7305766433879904206896) (lf 12148056197) (lf 12148056197)) (lf 120410416455883) (lf 3326247)) (node (node (lf 1695889) (lf 1144026463994839116) (lf 1695889) (lf 1695889)) (lf 11611185293) (lf 14295793812) (lf 3539307)) (node (node (lf 7822230220957885309060) (lf 7305604282303086018568) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015777091751) (lf 1630363545429098570) (lf 15033491552)) (node (node (lf 10805813389) (lf 828744804740546580) (lf 10805813389) (lf 10805813389)) (lf 7084410014100092207262) (lf 1720444884563640414) (lf 85769960947740))) (node (node (node (lf 188423) (lf 918839885153534016) (lf 188423) (lf 188423)) (lf 12416508069) (lf 1495239061920104516) (lf 3522869)) (node (node (lf 3288473609) (lf 14630568026) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 1558297154224275482) (lf 3416479)) (node (node (lf 13745439023113) (lf 1071957875511640072) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719513) (lf 62129856897071) (lf 774702706844860440)) (node (node (lf 10671579287) (lf 891794095449096212) (lf 10671579287) (lf 10671579287)) (lf 106115691323553) (lf 3318163) (lf 9371900847131911159852))) (node (node (node (lf 352267) (lf 112157702848584) (lf 352267) (lf 352267)) (lf 1400875) (lf 14966972619) (lf 3473729)) (node (node (lf 10403094675) (lf 8053981286) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 140202833862863) (lf 83572212826136)) (node (node (lf 828750302635278484) (lf 7231790286609372577804) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015911211163) (lf 958563) (lf 123155503644696)) (node (node (lf 106113677910169) (lf 6272613645666841002010) (lf 106113677910169) (lf 106113677910169)) (lf 1613893) (lf 3244303) (lf 12080431156)))) (node (node (node (node (lf 1204359) (lf 12214648886) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 891800692518862880) (lf 15235113123) (lf 15235113123)) (lf 44535120453641) (lf 3522845)) (node (node (lf 7527046286980775231620) (lf 8053981256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 26941055131685) (lf 14295916691) (lf 3359067)) (node (node (lf 117108525670547) (lf 6272523563778688778248) (lf 117108525670547) (lf 117108525670547)) (lf 12416622771) (lf 1859779) (lf 102262634921991)) (node (node (lf 15944730714125) (lf 7305631306099873546252) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956079) (lf 8523817079) (lf 864776898415689756))) (node (node (node (lf 9463472261) (lf 954865383637680186) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 1071961177267748926) (lf 12148056197) (lf 12148056197)) (lf 129207314784459) (lf 3260715)) (node (node (lf 1302663) (lf 14227996756) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 8120868937) (lf 3457393)) (node (node (lf 10256524826167014998022) (lf 7305631303900850290696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015642841255) (lf 131407411962059) (lf 1106040)) (node (node (lf 4228128799) (lf 6493947549655459119124) (lf 4228128799) (lf 4228128799)) (lf 9371810785588483047582) (lf 140204310388927) (lf 819749698234925100))) (node (node (node (lf 1237127) (lf 954868681635692608) (lf 1237127) (lf 1237127)) (lf 1515687) (lf 112713499443340) (lf 3391803)) (node (node (lf 9731940489) (lf 15033303136) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 122610245001371) (lf 3539325)) (node (node (lf 1677910025) (lf 7453376393276635529224) (lf 1677910025) (lf 1677910025)) (lf 12953526425) (lf 140203773485231) (lf 837753098406936600)) (node (node (lf 14966579351) (lf 828750302432985110) (lf 14966579351) (lf 14966579351)) (lf 5033730115) (lf 3383707) (lf 1008900882584829996))) (node (node (node (lf 1400971) (lf 15033172040) (lf 1400971) (lf 1400971)) (lf 58827831861283) (lf 16040845519) (lf 3227975)) (node (node (lf 12013723795) (lf 139646433427568) (lf 12013723795) (lf 12013723795)) (lf 864788446912544912) (lf 1008928926708908190) (lf 1008892087498440732)) (node (node (lf 1269787) (lf 8191020978444014092300) (lf 1269787) (lf 1269787)) (lf 1532077) (lf 974899) (lf 83570937610264)) (node (node (lf 106113677893785) (lf 7305631313796454940698) (lf 106113677893785) (lf 106113677893785)) (lf 14295802051) (lf 3178773) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p17142 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19602a806480cf0154033418580ea0612122c059048902460398090812701cc049428380ee0a0a0c3c075030d103e02d840e811b01cc046443180f210c2206c05b0819104e02d84128823016c208424b80b2092a124c0590491050e02b8142827f015c09f414180ae050209ec0570279023e039808e8d57122422b431b8b360c6a18cc59b06310c762cd831c89571664255428580ee0a12219c079086516be2cb85ae8d531b34355465b8d9a196a009c6c5002518ae362862a8c071b1430146878d9e2b7233dc6cf0d0d19e633d86788ccb19ec33246578cf6195a322c67b0c89187e33d861e8d471aa435146998d521a62348c6a90d211876354861c8d5f1b0435a46ad8d821ab2347c6c10d1d1a9e37186ae8cdf19bc353469d8cde1a7234ac66f0d291a9635286ba8c4f1ae431345d18da21742314c6d10c5116c636f85b08db71b742d845d38db616c2009c5d3002517462e8801283db035402a81ec8d13016434440f1837603c2542c59b159d2a0e03f8a8494e701fc54144458102111204fc07b013d111e040844688970204225425580c2095214dc07f05350a4e03f8292852b01fc14a429780fe0a5a530c07f14c10a6603f82988293017c0a4415180be0542038c05d00e1026e03d809a813301ec04c409d80f602720a5c05f0295064603e8190831f01f40c7419580fa065220bc063082d1066031841887d70fac5394a5180c229420f6c1ed00c903c603a80f103360612578c523005d2bbe07a814d80be0532321c6c10c851b0e06b86c295ab038403d863f0131053e02f814e956b017c0e88169029118ee55a863a8cdb071402c832d15a918fe1c2820c8c2f01d40c382850c7e185a334c6a50cd918c631886c50cd11a36337868c8c231b3c3084ac580e60344152803b0119298e077815502791e4e56282848bf301fc53144d389a6161a123c059048d02b62fc80ac8f131e241ce879295db0bd40654aeb80ee2aca574c67d0bc12b461ac8346952b2b440f8462d8c5a02b2344c2c5152919fe36886888bef01fc16780ca8893020422445f3815a17cc2fb86cf0d8a178433f8ae908191136040844c95cb071403a8ae495d300140344ae7865a18d2572c0f3065a2aca571c46500aa0f8420f840e953f2a7c05645fd8bfa02b2570c0ad0be61b3c2f0806895bf01540ad813e95bb17cc0564a999532091a55bc055156d192e2f2864a80d701540354ab7806a0192551c15b01aa0afc31ac055156e1a9431a8245001a000c5514ab780aa17a43068ab68c5b18b4124466b8d7219aa56dc6090c292a9e00980ad154e1742320c6a50c812b660ee834695af017c0ef814a8d0b19bc34245f58bea02b2554c365015a2aa40c241ed958207b256ac0f302792b4e16983bc850301dc14046d78dca197e36b865e95a31824312463f8d7218fa36ac2090a2d1a5e2d785b10d921b5c36a465d8d2e1972365c6cd0d9517ee2fd80ac959f0c0c18c4acd878e19c6338865c95970c0c18bc59b062d2b260ec83c0958f165c2cf85ae958b02b4553863a8c731b3c31c4ac38d8a18c2560c6250bcb1b142f246c380b21b0a55cc15b03d92ace02b80ad1566050a558c6e30cb929ee06383c094cb010453d46c3806601922f7c6d10bdd161e2c385b114ca1b0a2ddc5970b752abe368863a8c5b2ac431845ed80b22ae22ebc1bb033a02b404785f30d9e17b22e7c62d0c6a173c2eb85e10d062aba55fc5f701592abe5578068957b1b1433f4abb83ba017c19c814e957308641234ab780ca000409e4ab58da21922304c6c50c112ace3048ab18d8a17da326c5d70c992abe002840e8c0b1b3c302463380ae18ca549c057006a03540ad8065015a2a4c2f04aad8d72185a550caa10c592aae367862c8c271b44309467d8d9e19f2554c613154f1b442fa4aa587ae0ef2310c62103dd2a7e54f85fa832701f40c9463381e6175605685f70baa182409f460b8c161ae43194aa3827a01943028aa18d9e1782300c6d10c012a5e03f8a9694e302045384a9f848a2a762eb86348bbf177c3574a9b8dca1ac636b86b0953318d405685d70bf52a5e16c8296952b08641224a938d9e17ca35fc5710bbb177435f43bb8dc216e20cbc07d032d0ee61dd80c5077116ee37085ba834706040d145bb8b3e16ea533c6c90bb3176436a8a6695132a2432e46e18dc2177e2ef86d38da616c2338c5df0ce12a462d385ba8d2f177c33883c88cb31b8c32c45db8d2e176c36cc6d90b6129d618c86518b6229d43284a8f879219cc546c5d90daa16c2545c6cd0d2d1a7e371869e95131b8c363461b8c362a1e3668650950b087c16d829495070b641494a818802116a198c5a7073a0cc253fc01900561022323c62d0d9e191a53ec0b3016e13fa333c6cf0ccd1056031841494f70174072816f00e129e635c860a94ef02f4061802e94eb1b3436c4a7380c611d420a4a7188ee1132537c0e503a205a41064a6d88fe032a535c0fb0949084e0ea84fe841f084c059820e8a0303a417f44fd8a02031c27e4a698b620f1c36a86d70ce508fe11f8233005d299e2cb85b094cb1b8c3694a6385b60a5a530c21b0525297e216853a94bb16c432186c10db5296e21684da94b31b8c3704a57893a127c0174a5585ce15d2529c30707260d9a528c21b05ae0952431c851098a218a153c2e7054d22b6243848b1159) (q (ReplayFast.packedGroup 6 0x163c25a494585420a8c4a7826312892dce15f82c512912b060ad8ac100c90246152809096e30ca43164a4384f6294a520c553073a2d524a8c95112a6109c52049518842106c4a84a25884210a452141b5944a10840da492b84321b3a0dac92b0e6e28940318429036a290a2f6c2c50bd92dbe13b8a52944b1cdc4958a25036b145c0b8801f002a0c940da812e944b018c02e895592a610744aa4a1d93fe24da324c6290c91286e50d841f1439275e2bf83189393018c03089c9145924b62148a24925724b4031805d125610a44eb473796d21cda496c42112592db61c08190925b017420e892c8baf01d42eb49ff86fe063a4cbc99713fe067c4cf49978342066c4cb49cd80c6017c4f0815713992dae21f854496d3131439f4acf842a2b3a5b3c1c30c652ba61c0819693bf00440018ae884872adc2f082430d0d2726031806100ba10742148946936f1cdc25c87268c17182c0ad8161136d182e4e4815713bd050e125860b02852d961e38b638cf21baa340c5e70d02107c206800500cd2b3e15f86ce8b9f173c1234a9b85360dfc14a46938596091a06fcacf0d2500fe01f80df00e1285600e8023004e00b4259ca570965280653b841493f30f9422249f58b56171a4f9c4d1030d272e07081ab013105960b2814a938b04040a849c1899e06641b18181032624e2025c407009614b20d7c1af01ed26fe1058512937311e429f83f3088d1a8635786a093672c2422e49a383020daa4cec6a70c9d26662d583ad0b9115ee0e98b4889ab13bc26a85810afa14dc54d85b689ab13bc2bd84ef09a91a4634886aa932b153c28d8536931b012404f471b8b362712388c5a30d2d005e38d83870e22005c3868703137a020403f87310116263413d8af70e95263603d807f134516a62d4851b0b0d260e243856e8e231c442d18b228e0f2d7436446fd939227040ce8972802f005c1c287068deb26644e5836513650d6e1808318802f1c6c1c383d90dfa00941af801706b604bc5b0808100f601fc03e899904f626744ca89b9130626340aa8af70de926761af835b004a005c097899900f60d941e7899c93730a8415181a113f2098c4f9499580f601f44b382a1054626fc13189b8931f260c4c7832d132926ce03d807d1366272a4e2c651159526f6040807b08b9266603f89bd133206740cf89c4933326f403d807f12de066c4cc49db885a14da4ddc08100fa26ea34dc6570d3526ee24d84e8936726ec19689b313b606844c149bb80f601f44fa89bb0342263a4fbc5d30bba15ba1b5c27b06d614e4331c6af0cc51afe35f85d2937b01ec03f807d132227dc0d089bc93fb177c29c45738ba617742b949a9935228024e5c07b00fa270e4e1899d942a272c0cf899c9387270c4fe4659860629d2199c5a3060e0c6432c833296c3009405c815096bf17742e949c3938606844ca4a15833606744ba49a99352067450a4b5d8b362a325adc27b0da62ac41b3421d843a087c2ca44118a5e10425acc2c9039a2afa5abc1d906ee063a5aac5a50b712d4e07481d301952d4607481d501952d3e23e8418969b0b9c5344b07960e10325a5c15f12c90616070897c81e7070c0798184969301fc16c80ca968f03bc07989668bab015c2ea4adb81de067c0e1818515b604fa5a2c2a104320a0231dc2bd05da18ec1404b4383ae03f40a846e983b20ddc16c83b68af71a8c37486a10d5e154429b857b0b6d19d65438674826f09ec2a88a3081ef03dc0c74133826e00640994b418aa216e259fc59b0da52cf624d84ae8bb7176c2554b3b8b36174a59cc5d30bba15d259bc04908b20f942044b358602195c18b4b338b2214b2598c49b09612cbe24d84b4965b08e41934b2b8ba61abc29e4b2986120c9a593c4010a5919863308a8715092c962cf8b238b2e1a5a590c51d0a892c7e21f84e2963b0b641de4b1b8a42147c01742038936138a0fac20303ea032a58cc12309612c5e17382a88c332ac430c4b158c3e16c2589c59b0da60c0c558836a96230c0c1b54b0f892a136a564c2d906ee2b22586c0590d062af454e8abf0012091a585c365074d2c26224844d07ca1182574c40f15d201a2583cae900cd2ad607e8ab4960b075c07e818e96070d640a84b0183920cb409e41a981ee073c0d4818e95ff063c0c9810509c52a7e03a80590592071454f4af18a4a2bc21f7c5ab0b890fb61f783ed0b292aa603b82c715511e4e03b82c706ca1e4a57ec3e908112a8610a8ab71542091256ac05f03ba032a536c16b04191906162821900ee016455f85fb1586190456a46df83c229b2141c21705061b7c1154afb83de023c2f7862295eb11fc57a4af988f61052536c2e114d92bde28e854a95832b040f74af58b862b72579c30306cd2b960b5814e95bf04fc30285fe8c431a1c3104add85c215a21dfc3c106f60efa549ca93076d2b56122828506520d8c1db4acf8bca01a2551c47d15330f8c20a4a9385c21712531c5c305c20efa431c36307860eda0f6c1bb033600cc0f646e38cf20f221f4c3e907ce1652368c1710da1196632c864e8dbf18ac31e46918d221b6a36ec0f502951b4602281b315a90d360db8098868b0d142c6834c8d9f016454c462d80b218b22ebc0cf0bad173e02d85ce8d9b06f454946c585922b92360c86310c91aee0de8a628d7306f456f46b5837a2a8a034c05500d1) (ReplayFast.packedGroup 6 0xc72473c0450131233609184b69197166c58a48c98b3629d2463c4ef11c122662d088e68ca3166c3284897873a29a234bc5a10d2d224624a88da862f195c2bf83168b0b16642c24883897e21fa3c9c0c504191cfe08a85990dad1cde023809e8ca32cd42d845858db6194418c86990b0a12aa39ac223062d17c62f884aa8dc71b8c375410587e2041453b844c8e670d541a2471983521442384c1d907791bfe2d3839d0b7107ce0f980ca8cb304542bbc59b0cb114f61cb8ac715122bca1d3c3a70aee15e429e86fb8d42136a1d3c6d316561a7c1d342638a9a098a379c4bf11051bbe25f88848daf2a3436c86c9150e275c2d746c3962a069a35dc5a50aa616da35ac8cd0aa6231a349c5510ab2224a340c5510ab22322336c4c510f919a61cb85b88c67153c465419183222262315c4050c4b08f429646238b2e16643f9460d8aa62d52305c5990c0f04543004605846a14b2301c65f14a51806328831c897312e425d88868bff1b5c2dc45f18b0a0c622f1c2db0acd173e0e28aa88b0f07143c94039819e00e22b1c0d90d01158602c8b58858f0b1c58541ef8b2207ba048c03b012113562a884d48a07071c4f9441188e21042071c2d316a5024e0ed80928187038c061416583a20592254c39d1521129e0f08a6288930b5c53043ef8892111c24d83e509690f6629781b6874f160426d437188fe0b6c065436f94ba0aa21a6c30f068d0ac61d689f484c70e444fa41ef86f20dfc54141ed81c20d320dbc9df0b9d06d623f81e10b86140a0d8c60b1262182c0ae893c8357064444b854f113906462a98551112105e602080f502ce04c20acc49b09c904660ed80f681e70ef41f783b681e3148c21e854481df1584064856281870ac402480988183010c03840bf8602161a010c52f0d25005601080150842017c02e841d126902c62f8862b045500e601c8afa8127137c0c8408d86521ba2029c4a50b29005601084210e6e1cfc010841d036a056408484bf0c4a042405f80b100be017400f80150dde1cd40ba82010df606444e089390e322b6c492837f013100ce2c58593069d008604681b500be018c01089ef02ae017408481790ddd0086046806304de00842148a3a804300840da808d0066018c058801500a6055c04989c90d86178c3148269125a0854115829d0699024e02981570066018c4e486c30bc618a4134892d012610a44d84093842a0a94115405380c6017c21489f080470b9c1e6402180c6014c50b802104de283a010c1b500c6017c02989e101de01845048109011a273405f801f0d860afc2f086390c0a2c0450c80210332008c4cf899716ae063c50683631689008e0da808d00a6018c010819900be27840778109139a018450486c30bc2181458085e90c9a0afc06b80b1002a026414e82ed079219e403189110b610086031805f13c203bc08489cd00c2282436185e30c5218042f780330232129c50f806100c6282406b80c10162008c00a8021084a286c2958409140e113c10a808f0456267c14e829f0132024c50640538a2e06c4061808d036a058406a8033018202fc031806100be014c03285e10c0a18440788a2d13e2281435d819b01e607b4336832906c60f0c1db8a4a81e310a404640c3811a06d40b080d500c6018407880c3037a06ac4d08b690de609bc4d386b506520d7c0db82bf15ce26b20dbc0c1017e0dbc1db41b1811a06d40b0810900be01740b98b690de506ae0da81a101e2030c046803316d2045e0de80d51581030e0da806300be27bc4c58b69018503c605f80b1003e00540d889ff0131030e060806300be00840d086ff07020e34149870913d60a8415189ed04c6279a046c05d00c606d4046895281270e04149408d80ba018c02f893302b2023425384a912b603c4049805d00c6017c4998159021217fa049c05d00c6017c49980ef00c2251c06180c1017e007c1ec81ef027e181c3068aaf0cd22a740498937031e06b41b1837112b2252c164832d074e0864142824b0b661564299856b12c5024e02e806300be24cc077813f0c0e18042f78023002a10242278061128e02c403a809312462cdc04c895f12c20acc15a8465129e2dcc06e8632812703bc01c8adb033e024c08b8363053a0c541c740f1811a129c031805d0952256c25c805f1266056407781ab036e01740318923127e033c07841b78dde08044db41ab80460054204806100c601744a3805f12662cdc04b895f12c201e4232826f129e0afc06e85d5037a070c49f89cb126d023602e806300be24cc0ac8109017e007c312808d124606dc49b8191035617fa0dbc05d00c6017c4998159021218940468923016200540db80990df61cd40c0837f0e3106de02e806300be24cc0ac808d124604240db85ff82ea1bba046c05d00c6017c49980ef011a24dc0e18adf0c45023601c805d00c6017c49980ef00c2251c05f801f0322065c0cc81190bfe180c30285f1160204fc4ac80a106ee02344a2894a8c4b2cc439946238072067c08c41ad817e007c0d641ef80ba018c02f8933017e007c0e481c312b224dc0d6c1ad06de063a078c05d00c6017c49981bd01de01844a380c1017e014c50e81ef0c4a188c30486130d762c041948959079e0edc1b1836f01e224da50ec06300ba068449180bf0162018c02e801f002a06640cd8a1d01312bee0d08afa96eb))) (q (q (ReplayFast.packedGroup 6 0x2e5e06c806885df0a7c1774b95867625ca5c9c14706910cde19b8972925701dc4954b9192de1ba44b342679716099a5c7c52f08e22af4561840f171b00440104b8b81ba0b2c20f83d895d3119c4be42679236099c4b94ae792ca2d2c573409383722bd44ba81c50392259c4b284df012603f45744b4393b225ca161c9710586037420f83d9160725b4572c25f12e52ae60ee8a69829e28764b989e582da108448d49d983722764572896893b306ec5a18966931300844bc498584e625ca330c6610ac51bf62588b1901ed123e05886fc836b06d450e40d581aa2ae222ac45505460a7c4c44455930a0a844f2445390c21e7c08a87ec88a311444ec845312f9114622a845112f5037e06c80df091d05060de81408923119c286841d092104d60268134891f114424749fb83f214424edc103031d202e1ce880a82670e0c1c38132934b08fc19349918a36276a0bac17d160605d24a4c2e713f51c7613d808100f601fc03e808b134a264421681810e39250e200845e924315a42a4431986060c6248fc59b14d1247648f8943123a0a7c490494385420a8c4a14017817602e400b83b69283020403f854a923f247c4a082a512912dd62008b75164d2e2601584a1125f13a449784e2970f01fc0408af68c4b101c3124b858a4208c45934b83846a2c9a2dcc3970b72286a35fc5970d7d05de0ba827302ed23163d88115118926de3d481110f0d253e0ff894e8df726dc2168a5f0b021bea4dbc42d136d2e061da814a96ff03e40174b7d868e0d2c0ee8a1902950466274811909c52b6e022809e956f1004257464988fe2b6a176c0d7057a085c01a829f05da1924114464b8c962ada4c9c3a1060e0d9a058cb7d0162264a115c2a500220014317862904552df60d0899293ff162c4ff43d988e20f62566c0ef0aca11fc2e449fb94a60e4c56649939336066c4c940b1833e27ea048c03b054a02c40484b7b805204ba5bcc15302952dde10e829296e711dc4fc464b8c960bb21b4c30706d124be0ed818e924f077c0a7416182c224bc4934a958116206231dc217053e18ea09ec1bd02aa2a5409e415582aa25ca0cec19d0076023a0ebc0fd03ad2da6586840f0d9f002c00886ce96cb0f944ac455b88e6156a5b1c4f509c9186e30d81a2891f119424743f38b1e139427483f312b12d6e23b844496b3295c2574b5383ee2d161d583dc966b089c565404f809e28ea595c1cf031d2a960e98aa495c3015457040e581ca145a58ac07f05ae032a4dac46b07c2103210fc2970526087c2a2409381fa024a2f1c5430bc505860b0815b13692c2e28e854692a70e444a94b0781ae01a253cc395078d1c9e2158544802b005439346b9822a0d6a2b1c30306d10b1e08a88c884872dd429640d1838a0b1a048c0d10121059607a8164817f166c05f400f80b2090a000c15b0ac6107c53c86b9001e00045834911951a1b643398a8712220f32584c04d14fe04c2580c04d08112bee27c851295bf068c30d8a8495b70b545a84ac789ea144a18cc319143524ce1cb893288bf01ec040845e958301f404084e895530fac22d4a91828e05ea497c16102aa24ba544c5910b120d22541c521045e29de12782208e53132c39449d78b3e275a53ac1e10779065e24d849f032d287650e8870886b10d4287485190b212fc428499d933a14e2531c29f078d28561ff8a149477020451d4a61859e0a5a52ec2cf05aa151a525c2cf0525075e0eb814a94770f94017444b8896147c1f2852c945b0b6414d4805900a1ef21f8c3f10889231e46388da939702cc4e546238b36188a50fc2e10ad5283e50787e6943b213c1c9882c94370e5c1e4418b8946062c50d895909d1286e27184e5088e062c53b4a059392236a0dac1b51409202e1cb880a927b0c0c5ad4939927a24e250cc34b142f04042ca48058fd609ec4024a0f91fa09ec4274a0d86160c340174a078622281a504c0b5016e15aa503c313005d281641983a11025280652b802f023e12c204bc09708b927fe2c9834693e7294c41f4847908e294c4124835897e20d24f8c5ad0b2906d61ce8397101d03ee0da81df068903e607c80fb0b2927be189834683e707f40f949ed83a60ef22c3c2190b0d27ae1cb860c93cf121c59c49e1877a0d124efc5af158e226245ec4a1088d1306460877b0982221a21ac45d161210d453847c9897e132c3b847558f92132c3aa47d18fa212fc3e446f38de622f24ebc5a511c907d6287851709ee07d24e6c3e3082d16e65b185b8939702dc28346e1873a1b8430649c9892a2302350c6a114b527064d084b0936f14dc35084d893630fec25a477789861dda34dc69b0955262e4c5864e935b0b9c5b248d989de23624d0c109119119d61738a5513420f1a18cc6750631115e216845687db0fb420a49a7890e115a49fc93f09d126862ee8676933f10ac22d499785ce1afa2b9c2e70ae5262e34f84d692c7153c491495f822223224acc477088d254e27685c8929f0d7c0be4883803600b420443a7885a0e9a336c883097312e433688c0910722e444188e09053167c2d185a11051252e0a58344928f1484117852c928b146c2a78538927f11dc282493d899213143b249398eee132c43f49378a42088249ac6d30d3e296a2dbc6e10b6d24ce5b285b892631484500492d83d2249646581a692470b9c2b84911854a) (ReplayFast.packedGroup 6 0x3f44b3807500262afc00280c90056002c20a89790a5e2e3c316832914d1003600280c9016a03f44b380130056007c01280a1038e07144bf89750dbe261416e8981123625b420a897908420f62002c02b001a001420a8978800b029c4c08025003e002c00680cb019a00144ba80ab12da03f44b380130a5e11c407f89690376038a07fc0cd130a0614068c41d07b2246a053c025003e002c00680cb019a00144ba80ab12da016407e896700ea040407f80130056034409c8533052a25ec05382ad0b2a15041df896f06520864344862f15862abc33f8abf050a060c19b40a7801600140538974852b14fc0538594827303440068005143e25d2071c0750c5a2da41948ab881a3009400f800b001a032c066800512ea02ac4b6805901fa259c03a810101fe004c01585bf0b8616544bf81c701a225ec23684d10bfa1a3419b856481a314fc16240ad867225ca053c5bf06860efa006c0ab12da05b4006896f0432118c002897500b203f44b38075020204e400980ed0016029c4bc847b08ea11f44bf84eb12f626040e384d10a6a17ec59086170c822a74344838310020ccc47840a792fa02ac4b6816d001a25bc231805901fa259c03a8013014e260423f847912fe25ec0e38b9a814f086423180fd12ce004c010852f0c6e24ac34281c701a225fc1f0847712f500360028975001a25cc19c89d8801b118c055896d00b203f44b38075002602b42fd8abf0bfa2ab454e8abd0d1a00344c080a708ea25e44be852f171a0346231841d081d029e07e896700ea004c23180ab12da01640568aad0bfa1a340068981157e2af405b800512ea03b400c802912f62c8414d83630a0625fc23d897912fa14bc1f08ae3081e246c55c814500e1003623180ed005211f423f847912f225fc4bd84d10a060f840534005815625b402c80fd12ce01d400980ed00520714002816d052a2ab4006846308fa11fc23c85fd12f225fc4bd868d09a2140c1f0836501c610ca006c295155a00140b680fd12ce0714055896d01da00ac01482ad05f603444bd82c3153629c44b784cf00190346015800505f617b44bc816d01fa259c03a8013038a02ac4b6805901fe040415685fd0d1a0a543358aad01da00a448183e105822a6c2b5896f0b6616f41b280d10b2a061c197832b0a32134a160c059001614cc21984cf06da16542a082c086db16f428342fb800a05b407e896700ea004c0e280ab12da01640158101055a17f43468295155a03b4014897f05f625ec268850306ca25bc54d83378a6610cc1f082ba85f7259c16182c589ca1132161c0590a66150c160c58712dd0aee2f68978855b17b45748978852b05b407e8967038a02ac4b6805900ea004c23280ac84b716f42ca4005800a05b60a0897c81c714cc54d896e800b260407e896700ea004c0e280ab12da01640ae85fb0d4a00ac002897f01c614bc09ec41712f1038e2da80130ab614cc071400582ba00ac57c897912e602ac4b6852f00b203f44b380750026071455f85e5157a04f4493815302da2794002891a827b02ac4b6852f01fa259c03a8013038a2dc2071c0fd12ce0714055896d002600a454d896f02ba24aa055cb9500520952054c25d0585029e21983630ac1004e15d802900260954009825b12e20b0419b40a38a0625ea009c96d05920b144ba896f06da25b415f89710016009415d801301ce246c1648975003e038c4b480cb12fa0b144b782cb130202ac051802b00520a6c53982fb076e2c741898419020217b44b2800112f1004e4b6897d058a25bc15f8971059225d4165898101460aec0768029001611fc4bf8013014e0f0455283bd05360ca4189896907860f4c2a0850b14320d0c09e8964814f0b144b782c906da25d2009c2cb130211e44bd847d12f20f8423f897f058a25bc15f8971059225d405480a7057603b4014855d052a0a6c156836306ee25ac4b382150a06185400980350c8d10662df85410b2910462e285890a8906e60e581c7038225944b3896901fa002c5d0814a82bb11a44be414181b2191a005c00b12f2031c20c4067953225da002c067000a103a005c97d001625940e8896903be25fc2858515083a21fa09fc27302a9002e4be846715ca25b40058969130a073c0e9891b12ce25d406c86c4801725f420e846715ca25b402c81b901b614340ae813f0c1e182434286950d3a10342088491099a002c55f82bf0d7d04fe0ae8ae512da050409f864a8cfb09944b5464b865a25d206bc0d70c8d04fe0dc81dd03b225945a3813e866f0cdc4ba4647930a246a12dc25b12e517b623e8414849707740a8414392e209bc4b9400d86ca061a003c1c900ae0cb40038abf15662b0c006824a800f001c004814281bb15b406e82bb05ba0b644b6896f04ce25ac2f6864705dd0af607f8a16853f05244b24281857a0a7c32588630501058e0b1806a84af25cc12b896a8ac314cc14d40e780ba039c065433b92fe287433e846502a60334206800b000a25cc033833b067217944b6856112e92e860b5897288cb25f4233846512f22e7e1f5897a973b25cc19d896c956b085415f846700b6037423f847912fe25ec03c8ab512d207045cdcabf157a10744da4ab580f2119c02d841d136a1a0c55e8a9d157e09140e581c70652259455a8966973310744b880dd006a01a42f0867d0586260423c89b512f5)) (q (ReplayFast.packedGroup 6 0x19a01bc97d08ca001c4bc814315ca25b415f89851236035c02f8977006e10945708079173d017e003897907c6001c09e405b806e10945cb401386520004005815302760a7a003c97d0816050c572896d057e261448d80d700162e2c009841f08ce2604003896f00fe0b6c065805f12ca01a4376805a80d307240498974800f2b944b689851236050c15f8467083e2e2c4c0840b00260864003897505c201a4049896515aa01f4040896712f6071c1f0897f0b86287c00f85330c7a1a2c14281830865024e170800b038606f44b3896900fa06b4065406995ca25b403b8467130a246c20f8143057e035c02dc0550be5001e572896d043201dc23389851236107c0a182bf01ae0154000800b00b61a1c55f85e1158601ac1228153065a001a02dc9851236107c0a18ae512da0afc06b8001001607244b2805b048a2aac2f08b7900d5016e0e4896506522d0a02bc42508a2037c1ef8b970a9e178433d8430804b063c4b3401392f225b4009896b004a26045c5864680270afc02d814108c6099c4c0847908fe25ec4bf807907c210740098abf157a1032009c0010016072c4b28985123626d43418685153a17ac035806902a6004a012c2e3156a2e6448d402186b20f7200fc2bf01ae000400585e5158601ac05581531696004e1948148802325940e48ae6801b1474296400782962592002cb5712cd0006050897915d225f400380211302029c0b680a112f200144b2801301da00344b481bd0002175409f891a801b001c0108981014e00444bf816d001a25b40508979000a259402b8013003e00944c28649083a246c4b885f301261a0c3428a9d0bd602ac09d806a812702844bc841d00422604008897f130a246c00289650026015c003816d014e17cc4da809312f500864be80a112f200344b6816d002626140684007801a25b40508979000a2594009816d00422604297800712ea0b4c4b880dd12f90086006896d000a259400980ed05c20b6c4ba896f03920cb4575400d930a246c00682d112e2035c002896505ba25d40e482d712de01dc0098020801b00444bf800d12ce00144b2801301da007c0128029001605b40518981014e11fc12a80cb06522acc0de81c912d225d42e189cb0a0a063410583bc814725f4130891b014202a44bc4011960605b4050897901462604297800512ca072c00980108147028c4b8800512ca072c0068967002603b400582d502da029c2ea8ab301c6054c194832d12d225d41eb80e9076e062410640a7801a259c015802900ee01e44b780a712f5038e051897102da00144b281cb002603b42ea815b02aa09b448d40a38c8e035c0028965039602844bc800d12ce004c0158029002214bc4c080a300ee01e44b7897b05b6029e23c85430536063422640a3800a259400981cb004303b45a585d480232c343678412801b00340088981000a259403a80a112f2004c00f802500160b540b680210196039c074891b12d225f40ad846716cd00860088981000a25940e18075014225e402b801308c611e42fe897b12fa1a14010400d802226040028965038601d4050897900ae004c4b880d7014e17f4342800d08f225ec4be802187c21074206400d92e2035c00289650386004c03a8057014e17f433785f5155e2b944b6802112e60cb44ba8329001a00444c0800b01c625fc051896f077e2b944b68219000a25940e180130056002c2d984f1099e13444bd844d0a660a141b183cf076d028e0028965001600444c08971001a00841948ae512da0cb44ba897301c625fc012801f0196035c0e1801300ea015c05385fd0cde17d430980ed0056028c2d984f1099e13444bd85430899028e0058a090782150c1b180a281c70f3c25340a7800a2594572896d00420cb44ba832912e200340088981014225e4005846f12fe170c1df4021814225e4574897101ae029a006c0d700222604572896d000a25940e180a112f2004c076802b0016032417082db12ea25bc1968365001a029c0c3846f08d6133c4bf897b089a157c283401182da02844bc847115ca25b4297800512ca070c03a8057002617ec2fe8a9d0d0a00840088412814f00144b28075038603b40098ab2814300ac20a800512ca004c076846308f611d44bf897b12fa072c03c814101421752034c0a700d102ae58380a780060912050c9851696246a006c615158608641968244800b00ac050898105760014050898105aa25c416f896d00b203f44b382e112ea0b6c4b783650432035c0068075002603b44b982731236029c0a989e502d601ac4b485e10bce17a41e286390cce184434386270c9a0bc41d281f1050a061c23584d4814f0014050898105be25b405382db12de1a24194800b029d029e00280a113020b7c4b6805901fa259c170897505b625bc1b2821905aa25c406b800d019201d400980ed005618bc5618aaf0c262afc142818708d614cc05540a181c618bc00280a112e20b444b682cf12de0864053898881c703f44b38005014225c41698975059e25bc1b282d112da086400680c9002603b40158aaf0c260a140c385330a6a02ae267844d12f502860508979014f0014064802b08290286050896d130a246c02a80fd12ce001416e897505ae25bc1b280d7016a03b400584710b9e066405383c3078a25a45368972814f035c31d82568143057406b800d00b2) (ReplayFast.packedGroup 6 0x28ea18dc01514010c6600a8a0c862700545034305802a15ea17dc0150bed0bc600a8b5085df00545a4423f802a08fa065c015019500be00a802e85c3005452b41f5802a07d216fc4f516c622f427342dd857a19b2169c27b00d10b4657f84e6859f15344cb42018402145a0f6c51704020382024c04903d90b2608a85da8097101c02584b48587027c4c6804700190b0644986ab10e90afe00a8af0857b13d428742bb89ea171215bc0230cee177449142ad87f612ba152c2bd0295057e48e815f01050a862b285c4853f133c222429b8b2612d214ac39314c6294a146c54f0ff10a162c984b0850315142a582db16ed09b60c08b1284cf137423b83f0806b02e41be83bc804b00d40124257894612840174255905621bc1c9884c8493171c28342478a2e075428742458a3a029a120c4ad14d508ae0638444840f147430240eb80de081c075414389961de201bc781006e21344378807028623fa114c38507120e340e3879d0f721e5c29e878484331494145854683fb2db41bc41f188922a5c1a3418380fe0dc20aec1d906ea276a039c18302ba1e6a02ec05d00822dfa02cc07300b1072e371860c839324e43bd8887098e238204dc1810135071e1c687ae83870c0c4d084b6837b16ac27a85c88377059428b41b980de09d20dbc28b044106ce55b858f164d06b628e8b8282c706040b141a383b6064a0b1c3930cba058a0cec2b3056e14b459b854a8337165c36b418d8b2e1a5a0c5c80b107106263ca810d0ebd01e60e9807880f701ec15c416b86fe0e14569816a830f06044c58a8483071e240aec15d03061e820c2ca7f0269060e1d0878a82db2a140f2861a821f05b44db810f021a1fca0b6c7750ea604543ad416b963a0ae201bc0370f01058e1c9836882bb0e5c1c9879082ab0c0c4af4149947a28cc2b68a3e8287079418c4141887e117209fc52d001a0fca09eca5104aa0b7c585413b8336286a09cc3970ac5042e08e8127005d02ae2d280aa820b10ec5c440cf819e0672073c02901cd03fe23c85e280c3018458a40fd86ae2d4a022c1b3008903b61898a1881cf00640c540e38b3e2262070c0a50981037e28f893081bb138408240d789be29c206ac0d50842107420d895c81ab0354213842312c10356527842912b5034617285570ae103362a989f6815b28bc4d582a1146901ce03988f70ab223ea039c5510aa623d202cc8f911fe153c47e403b842a0164152803b00e618bc11585ef0c5217445628229060a042c46440ab8a36156429840a98b560d1c5c0834a814f152c2a282db0ad102963e48765098621f2041c08308aa261a051c303063502860c081e50726068c30c8368813710b4350853680bf11dc02f4083810611544f182a513d1024e05a8792811b038404e40799526172203bc3930742215203ac27b128901ae1ae81290962164c24e849f134901a629c866306cd011607080450135019e1c98a530ce20f2a032c02d05260a6416d80f080c70c241a98125064d017e1f2844c80b7121c4fb40578b42235a02ac02b003a04ba01ac0350986132445c40378f6e0434403403591c212f446040258ef600943bb8772804b12ec3b8401f84ba0f72009c9050d85004613d8992801f0784282400b851a152a004c43f0a95001e0f282e71422284c29a8a0a800b16442c48346800703bc2b484790a950006581897300020afc1378970800311945818011000e259400180cd016a261448d8001001600dc4b58215006a17842f386391556189c122832912e6002400f8971050225bc00783c307aa25a40de80d50d9a066403a8004801f261448d800b006e25ac10a8003019a02d400880350bc22aac1228329001218e400f8971050225bc123800712ca0094374800f0386259a004c00712ca00dc4b58215006a1784555824512e6004400180cd130a246c02a815b002625a434383d5001100d601b896b130a246c01a8007000603345a58064806f09a44b9400980ee01d4004896f12ce02341224025800e259400180cd130a246c03b8075014a25bc4b3808d0c69007e008800712ca000c0668985123603a44b481bd0c6a25cc19483d3003e01dc03a8b90803f001c4b2800301d225a40de897d019a261448d80550d0e178400f4011800e25d400180cd130a246c572801112d9007e2148162800f00040058151173a00dc4b8800712f200040058151029611940a983290006033405b89851236015412082bf00ae14bc4c0897d01d6107c10381fd02d601ac00f85e115560cec12285050012170c2d58abf12ea0d340e2802480af00dc4b882bf130a246c00389790002002c0a584650006033450e81b6806f00040058151006e02b44ba40378006000400581510296054c19480cd130a246c01b896d05922a8433e40378002002c5ca8150800f000400581510296000c05b8985000e25c4074817d067a0cd41f64007930a0004005814b00060b8c5d080ea8007001c4bc8037000611ec0dc897e8007001c4bc814315ca25b401b800312ca07244ba800b0386259c03e8063039625fc36f898112fa15b45a4896f057e035c02d85e90c9a0bbc4b9826912d5000e4be8465000e25e4031814315ca25b415f89851236000400581510652016c2f08aab0d120914124896f000601fc1f58a99019625ec4bb82db00ae260202dc97d000e25e44c2891b00b6)))) (q (q (q (ReplayFast.packedGroup 6 0x18343758679078e0b9c0e5432d884621b4409832d0aa2169c2ff42d38846209c26e87e1073a26b2165c38300ee0d741be82cb087623dc3c0886f105623fc42685a505a6106e0f2838b0f6d0fe628e822109450b4e50d85b90ce6153432f8b6f16150b2e1c1837d077212f428e82d300ee09cc12f826f087606d4165887101b20e243f342cb870601dc1be843b04de0d741c583f881b30b9c33a83c7144e253451b867701b2107c2ee82cb12450fe643281b507720e240e582e7122a2d320e5c7e10f06154c0e543eb96be258a0e5c1cb0eba0fac3df41cb873a29040e586e703ca1774491875687d7079415b432d884621b440987c7002220ca18cc8cf0faa20fc40e8a4310c1068621187e7109e23fc438882d141e252208bc1e50f0500c601881a1022d0b4e1f58aa30a8907460ac89f882fb091c1068516829f249c0a781d10a2504f652e82fe826f04b4196407782fa0e0c1be813700ee0e2411c813d0846226c0c788950f9a205441b851b05a505f61c1837d026e01dc1dc83890472003421180ef031e214c3e6889f1232265a09bc23907060df41dc8137027a1342095c407025504f61c4837d0a3a04f419385930b1a0c2c186850a827b1474281838906fa0e0c09e8b2115ee029c277817d089211fc13a8a650a2504f602683230632140c1c4837d07060f942048439087e143428e813d07f2151c10d828f04ea02cc17d850108310fe607f8003049a088209ec51d027a141c26143198a3a250420383ff06320c9c25689f0826f0e0c1be83b9071204dc25e842301de01640da89191492251c14c8a3108da283c1fc841b149a2aa44588857116a1b8440c413787060df41c4829b025a048425e8137066614b209bc423017602f409b4285850a0c9a286ca650a2d0a6e14d83268a0708e428183270b2612c4336450b801a04f426a84c30086141e52e82748a0b04f426a806d04e9140e3368129039113c606480b709420bfc10d8274826f159c03f83b90e961c34390874f0e9a06d409b446d919e11b441f44eb89d61a0435a44bd84720032032c065097913be05a80b70ad105f616a82fe80df01bc0be44eb91aa18cc4684067909221ac033882689cf22442ed44e1912212aa26ec42300b223e443586ff104d110e2218257125d06ae45681aa89ab0034195828089a710ec0da41e783ce079443444d181de133e21184cd836a016451f44c18f4e20ec40c88a70142215a015c02b098102ce06280b305fd13262ae85ca898f110c1e744c385261282260c443125d0f561ea83dc897b10f42a544bb927e1392259c8c711dd129e4fc80a68357227c43c84891119063e0d5818e894700341958af68943000c2a3449185b60a4a242c5470a92020415f440d809a103223ec72d0e4a1c5c38286f90e3a1caa1facb4f07e911ee37988e8826300ac00e813088df032412441ab835611ba23aca2512a9113622688de88e3249c2e4446f8d262282236c27b0fa911ae24288b4889b236447642bb819229ea0c8c2d50ac9063e0c8889c81331ca4378404796ea250c2008a1508c2011c00a8b85013202dc2268a8082770ce42d5813909ea0aec1688479088e0b7c015818e82730ec40de4127827204ec542411d92862dd4593811d024e0cca233c23916661192211c42316450f664a1812907b108f65ba8401170a08f400a446586ba2cb21bcc943170a0de455b442188022cba1ecc40107c20f6421084b4847f250c0d98ab7080208fc25b412b87fe0c6208fc12b023e0cca1f3c7c510be216c03a883087c32c9c4a183e116e905762c6815c84830f9c12040e78056039a1ecc49d13610f5e2cd8910832f065c37e42cb85960f6207bc3cf088e031c07b83d682bb164c0ae8b6288c716541f484ad160100d605d803488ab222425f88c288a3145c012407989ea2b1c03c85c8886300bc06581f9086110ee4148b22847f048424e823e886700ac223424b82f6092c218c17d01ea05ea214c58f0b22162408381df03ba1722183c30706d5109e19d8ac688471684211442591ae13bc46e42d3860e0b4a211c5a3103d108624f823e883b0f3c598415d89ea057220cc9cb0a2505760ae85c8882b0ed45c9441396162bdc2ae8444881f1684451440d81f204c2205c5ab069e09441b143f3893e0fca201c11b06650fce11d822f005d0dde170837687c70ea41a243e18a3e14841b843df83f205ca1d7c147075e0d121d5c3570756051c1a243398b560ed419c43d782b211dc1e743d582ca0d121e9c21f0a910f3e24d811887970b842ca43c1893616521dfc1811269010602084b4877b0ecc06543a58942128c2238b2b09cd0dc6096837086f31274170810b080612da1bbc10b096107be0eb81ee807300e41554375933211fc1584371824200ba1b6c20b06d30d5417e83dc8247048c4a74237828a00ba031c23700c5062e0948b3080ef062c408818b00ee20ba0c5c18b0726202c40b436783d2004e045801286cb13e44fd4363959a171a1a9c2e109610d3624d8b3116c613d438c426384c6265a1a1c2a506890cf617982f901950cee05b80c704190ce627c85c8866f0c4c1a542c18582222a19ac5f9152e1732197c2fd065d005600a84b2830700540c14257802a095a085c015021501ae00a806a809f00540274333802a2c6a197c01515d90cb600a8b5883e700540f9432b802a) (ReplayFast.packedGroup 6 0x2e409880d88173056c1c48adb02120e0c026851d017212f4015801b08c614bc287820f00f2053c06f415b80322cb2003c0af01760bfc00341578b3223020a7c4c1041e1ebc009c1e70025053656384f506760e9416f84e308662caa052c4f701260bc453280a481bf1d5c3b7875306ce1df203cc20f00f1005e01780bb002e0d8a00cc325003101160228516814b0cec56d81090352029416f801a814b024c14b815e81071e043ab87630ede1d4c3b582e7090e022c4838b38806317e454b85c680330e241c58018800f02ec05e87030dee1c8c386874b0e9a1594003401986fa00641a881a106ba01341c1831f00620722032cb31004900c6139825f04de09a4070803109ea080c21383ee806314241218527142a101c20b803100ca053c24f810680cb064c0e781db0a2500c64c6814d032a00c4110802f002e1d243a5874d0a9e020a018c195029a263414b8a970126055c01880a50f8d00c64c6811700ca00c40b080de8063242c486890f120e00c4480411785ce1f6200cc389003101e603c87c681bf2d3408b8a8e81b32c0425e40b987fe12f2050c29314e60314064855f0492173204fc7030dee1c8438a872301421d1a03cc79f10ae072c009401b8f8e1f0c3ab87bf0f0602843ed401984be0d741a8804d07060df41c58325003202bc05c8b61002e1c0c3908715041a1bd200cc0d9013e0d441be81a1003600642e38a731615006606c809f00320d441ae837d070606841c580df063e056c24d80790049056e2ca89b9125d037e00e801b01be056c2e285c716b629cc2a4415b8a3a035206fc01d0b1214bc06a84110a8e056c2e540d5803a006c2af855d052611142a5409f864a027c598835106ba0b2c012409f81b20df41a881a10706027c2e285c703c20edc06482d90a8e15242918444813f0d440d080d906ba027c55d8470813f0d440d0855d0abe15341be838b01b2058c04f8325063e09cc12f826f04d20d74026838307da037c04183b701aa16541f8854a81ab10a415f408390ca020c06a4163832607640ed85c881bf0df41a881a10abe0a4c014838b032a09dc2a6832504e6097c137835d009a0e0c06f8af5076e074c28981c882b729cc16c83b7005a08aa06cc58b064a12c429a4083822e247404188eb02b603640b0c76107261d7206fc0d503c6055c06f87c7022f045c3ab40df81be02920abc7b704aa270a052c0a510ad037e173892300ca1af43b086030eb9035606a87c70f861efc3c181630fb5035606a88b5056e215a06ac0a5056e23aa052c79f102620cc433808b0a7101361c4804c80cb05844e3893b02ae2772026c04d047203541f080650706214423d84550a1615442cb89970fa1013611c80d507c2108c1a88b29009a14b44a3845f0a3e0294031811b005d013611c842306a22ca403280d506fa0c242d581f101be046c1fe804d0a4e05064de8a77005d037e11c8351165216ac1f0838b0a4e103206ac065084608e41a8838b06fa2ca40a081af0a5a251c2c785890a3e059c0318129023600bc1a580df1582098406a847c82cf08e4211835106fa01940d789470a5a2ca41c580a50a3e04b409080f702cd06be032823908460d440a08b29061206bc094804d0b2e2bf42ce866d08f6115428585510a1e13b42db41af8472108c1a88b2907162c2411c842306a22ca4032837d02820e2c1c183ff01ee24e40bec17d0a1d0506032823908460d44594830907160df41c185ab0a0605042968363076a06bc09f837100c604a408d833301be02bc23e82ff0a1a10ea1b8c0650472108c1a8837d02822ca42d583090a060d8c1da81af027e251c296838b014a147c096812102cf0dc406f80af08fa01c44a84141884616ac11c835116520c2402683e9028204a4204414188460c242d583e904720d44594804d0812013409084ad0b2a026419940658472108c1a88b2906120e2c1be8383170e12f428e804d00560f841fe80c30b56038408d8065049e08840a08167068a2c740f089fb0cd90506147824f09e209d42b4813d0a022dac4e585130cd9030e026859501f20194127843b044212940618140805708e41a88b29097a01341c5837d005604a408d8883083e128a015c30904720d4459484bd0a3a118c2d5804d170e0e2c1c18b0900560ffc1b884a7016e01c427845398302263a29ac35d01c1014e1f480528a63143c297c5bd16b61512264c44516e61322292c32b0526157c590450d84c2035201ac03500c90d2e184838b06962b64286402b9652048409682bf06120e2c1be8383093600ac1b8824f04420a3c292894b068a077c582815880cb0afc032802e883f11245398a4b083e0d12292c70914ea13920dcc1b9019500d605c80351282052c5444515824204b409bc02f07d204da263c9bb1662131c1b8450d86120d1c1c18b2906fa2b4c21d450b8dde22fa283c0b314c22b4c00282208a0716ac1d98251068d13760718b2289a30af4012443b8696107e0bc827482fb272c0be441b8b560afc2ca8b7d049e0b821f3c47f014d0f1e2a98922865b0f9c42e42d389d6248c3e087d313d61f5a165c2bd034107ae40d880d0f1a060426d41e783d607943d841cb8ec6079c3cf41a180ee0d741c182cb084606843c0886f105623fc2d3837d109a016420d85b883430e2c1c1807705960df41ae8389084606d40d0832d05a6)) (q (ReplayFast.packedGroup 6 0x9c405980431272048c02184230a3a02cc00683ff080e2e1c1898939010609c407e835701aa297417183f70b2e128417b8277151a174c35e86430d1e03a405480af0552022c3d640fd86ae046c1ed8a908107010c211851d016600341ff8407170e0c4c49c80fd02360d5c06a800701be165c25380c9094209dc1c2837b00f209d409083910da62ac4579884501c6165c1dd80830b7504861ab83dd02d21cca08dc49b07820dec2d58197097503561d685ab05622664209834914fa077c0c140b38cda010e28e842300860e141bd83550166126c15e807901aa145a08cc75109961e8a061c76d099621ca059c355001a0ffc1bd83850a3a030c03c84a700fa02cc063802907a21b544a540c386aa0eb406140b386aa01e42538275016e1b540604043870a0e1c28e800d170e108c1bd8043075a06f4052404391060d5403c807d098602cc17a804304e9045e0688282820b045434d86b88207015407b40e98ae215d4074854d0aa62c8421582c1098a121c45440e98b2e15c42ba854d164210ac07484c50d2221ea074c88f090e22ba06fc7f5098a1fba06cc143110903561ed827514ca12c2032c1f7040a0192061c0b909922c842ae80c307ba0bf457d82fa818707ec1058064801710fc5b5800b014e11fc06382d0801310fc5b58009051600bc12b84e9163e040c12d40b394fe220c2218408815f21dc26288aa81531f7426287ca813714745c382bd01360e3a052c00d0a3a220c53f80770abe035414984a2813f085404840938856024a04dc41305220b842988594812715345904083884a154c226407796162c8414980c913f1013613d804c80d717e414b8a97066a031423740678b5603141da836280cb2e1c029c55f0aba032a026c1810df5011e2158af6806b146c04d402b83021eaa00cc421008d001e1be80068027153c4fe4007871608e400981a1006a0064026802b00b203bc1c4830906a2001c1c18053020a038408d812500ca0a64017806b0e1a1c8c4cb874c80cb093c2908507044209d454b806480a7004c0d0803500320424026802b07120e0c070811b00a6162429683f702ae1b6436985d31516296435385dd09c20cb416988d2806b08fc003402b80260064015800703420c241a88389070608e425e851d080a038403c811b07f219b403c8247163a06ec1a2402b800e06841a88389070604a4090812d006a08b41f04019802600ac0d040178b561052009c3890026005c00c800700ee041403381290236018c2d58309000e08e44de83330a5a030c0f8814080ef005c2d5801300ce046c0948053809a018c18483830472055c029851d06661d2c38687490e460fac3a6405380a614b2033c01700570c242328012802f004c00383d905ba004c00383d9070608e40268017024a046c015852d08be0cca015c10907ee055c01586d90b622a2c33284e1063100ae1fb88eb0fb2055c08488650db21b6c2d8899715161a8c332854d16422c2c2158277108e272425589f303d5005e003823908ca119c2c9858d0b220c2c18683fd080a135400b4013800e08e4009401984d2001c1ae801387c20382003c38b06fa001c033801900ee00ac041801280cb05e41a2401380c60c2411c8465023601940098afc8107062c033402b81c2020c096812100ce00640038077071208e401580f707fe0192035c59908da244a033c2390032001c03b804d013e019c1c480930106042403583f70a5a0384031840280d701ac460409f800e020c1c1812902fa0722041c019000e020c03b407d8986032425340678032001c0334079849e0944261406780ee0e2401540078712001a032c13f0a5a01f419940138b161624296811911060caa003c04d00ce001c009812900ca23aa035c59909cd01961c1804d10ca11ec032854f11c9019e1c48067000e004c09482dc80cf001c00981290236049425e80d911061492009c00700260c24232401b83020e9a009c0070026006c11c84650b2616342c8830d0a5a24bc1f2844716ca11e42e2401b80360e240098383000e0134232830d0cda2194475836502a205dc0f1847b00ca153c08b88490fc209ec0334065918216644cb87d88037004c1c48007009a024c0354013871200ac00980190712001c1c182390a3a12f4232888314fe164c2c68505027a02cc13880e902e9004e00384bd170e04ac23240078036009403280070026126c07b8121025a0f3c016832b095d019600380650037001c00983830299001e0038025009a004c00d8389012601e42d580190612048409680a9049e04da049c74b0e061c8438687310e3a1d1a041c2391651006e03c800707060134084877b0712219456d814f003501e60038025000e00641c48383041e013443287d90ef61ebc0f388a501160a1439b899a800f03841c4823900260064026838300f20c2459485ab067204840f8844b0152093c28a80af041a001a03cc01300f22bbc1c1804d0472143c28b84f70212027c56d809305e20294041407984720064142401380f2004c06f815d0049037e1c480130616163405080d9897a02e620983e515ed01e6009830b098e004c1918013061616442c6859300320e2405083210502151c14d855d13f1004e00984d10171004e05c8389009a0e0c06c810915b60d3410780790fb2037c3d780131149036605c8019064e14ac59740b982b6) (ReplayFast.packedGroup 6 0x130c0a283a9009a297405783d5009e0062028c0070daa2e1c002404b896603ac522404982461ef2021c2230083165c2d88317164500fe13d899d150900ee440818d110d004600883a10bfd00c633c86570cca049a00cc4b70cd9002e4cf85368013081c1fe851d087e002404b800a802b166c300400581c20d5400a803100e2006400b8005080200fc23040198a5612ba002c35504ea005c59383d1000900560708355006201c402181c906f6005401f827104d601041c28387016a02dc10584ef0832144c00c80510076012c081403b865212d4247852709be029c10f8059145228bc51a8a21135600ec34440438b560eb40548998802b0d5401881c9070a0dec04183870032010c028805b045e08ec13285290a56039c00a807d0532012202dc355070e010c038837b04ea0bd402d804b14c202b2025c51d0986012c5bd405b87a20f6c1a281d7091d014602d859b0f0d00c6130803102660144046814680a30e1c0288030815b03bc02c8a2f144226ac15187d880a30d540e4838506f61124041825104ba0964073801900860144203852700fa000c0784051801a012607780f080630384018825916ea005a018c38703920e14041824f04ba00c419f834104b22dd402180490a4e101c1e5404980a20052018c35503920e141bd8449010609441e183dd0062096409b824301de01640248957146a28840568a2f02420bb2018c3551252274c1aa81c9010623bc1c2837b089227441e18259139e00c4176414784b2005a078c059015a1f62038c58b01e1010603880c10081050e2cd893c828312bc1ff810a8273163c31282e081630ce409c80b0801314743158008827b0ddc170812f87fe12ba08dc06d005e0ff4051c26b0a59016e3d287b30f6e1eec3d3855300b501f609786dd005204ea00cc37b010610040a08019128e0164077859b0532201448940318106166c00c88eb13ae166c1e183290ba61ab435785dd028601f402c85b7077607340188895130622c2018c13d113600c4459407d8a3a01e428e859b0ba6177434785b10cae01f444a877f0f662124458811b021a028c1fb813e80fb1b4c52c85d30bba154c30686bb0ae20e4427682e30a260d144ff80e70296075c0b2802902b201f20a1c7cd0f9e00c43f04019810610040a0801900b223bc4eb85b709da26fc4738460828310044a3837b01061474261813b018a1b7425b413f8446003209ec0ab128a04f43188688827b01d44a28279074504ee03c83e3098504de28e84a08263146c4fe40a18a3a100408e894704760b8400a80a10215023604681b307e62ada096c51d16d504ae22083d2824b0ff4202831282471f5408a878282431e0c0868756823f0604401411985620eb408c836900a5007e4cc8375075a0ac4109801f09fd01f603e84b4823313ec4cc409b8136080a07dc4f3086e0b4200fc01f01f503c62c7859316f903ae0d588f308d6227a041c3ad06ea0ce41b68083019503a604a82f901d5039e0fd8b4481b3032c19e809501d503561d78147068a27b40bd40b3828e0f7a052c14702ee074c1a240a187f603c421e83f480f701fc03d409b87ce151204cc3390b56014c2e289f509ee0ef2041c3ad0b560ac41aa855f04a2020c1a1408d893a0ab2037c37f045101ae28e819c809b03241224043931a023456d809d165e1062018c5531305008641a883c802f026c1c680310136010c00b88cd0391005e0188939002e026c1c0842309ba16ac021802107fe101c58c806b0b2602cc074831a80430ffc20389bb0626039c19983c0802f108c26e85ab170e003428e80170086101c1ff83130b2a03641704017813600c426e800d0a3a108c1c08021170e16ac021840707fe0c4c1e0859508c602e40508449051e24e42d5835915a2005c02680f30aba014c0f9806e808719b4018c09b09ba108c05281190402026402185ab071a0ce410080d50062101c1ff831b06261484110825303e9010e021852c823307b404d40a58136108c5c3800d0a3a047c26e85ab06720e041c680a50232101c1ff825f054a0c4c1a78595009a143a052c2bd0149047e100809a8237260c4d3854d0e4d04662d5800d0a3a101c1ff83130836127c2ca409b813603f659180f78b42237426288808137026c26e8423067204ec07e80d501ed03f604d842309ba04ec19c80b101ef03dc2078b2281ef165c53385af0afa168402b87ab10820efc47140e99646037e2d0873a81ab16ac18783b113ea102c0f782a4816316ac18783b113ea102c1b1814505b607f204dc42309ba16ac06a8021000e165c5c3800d0a3a101c1ff83130b2a0f0424f82e101720a44145821b032a0b0c04d89390d822b441ac8391151e037c59181e30b4202c43d540df8336037a06cc24f036d03560038b230b421fdc3d5873f1175030e27584bf031d013657a82670a89010e2c7811f096900861c3842309ba0ac42d583ad00860354211804309ba0eb41ba80210cda266449c835706f60f74074821280430e14211804309ba04ec4cc84ed056215342d583ad000e03542cb80210eaa046406180d901160dec2d889f70c3e121c28b87ef03c6069c08681890ed201343b340e9883a2cc459e83e501ed02be1ab80ae81ab0b5456640b3849e24da057c12104e902a64f78ad70689020e1aa85890b220eb428183628043082401040438106))) (q (q (ReplayFast.packedGroup 6 0x244cb88128013239428d85ab070e0dec3c78009101d02162a780838bbe264203ec3010cda0af450288e5000e188c03e4081918201fe2ce85af0d96001c31186d880fb16a44744065800e1ff201cc22f049a09d2015c0390029005e01588e50b36005c388881e802f1c1c00b404394ce005e2d785a1000e1fdc4ef80650b5e005c2d0857f01be026405a8043117607d416387aa80cb03dc2d7405380ca014a02dc06500b501ee032862080f301942fa4077836205cc3bd404795621a7c0c08047162101ce3ec88eb0067019428e82e7123e166c2d88679004606fc2e985dd0c8600cc351873d007615d44cb89e701b6120c2a682cd114a17d45858b21025a17bc13b842b11b60a9c1b78223019e2c9c58788c080e304e40a084b080af015c591406f80ea2392035c3030b361b645438735091200341fb8691012627da033c7f10f0e022c3de40658e82019436485af0b421ce2032c5d90e81018e03f8081017602f44904041823e1faa015c0070fed005e211806700ca00ac035801704462c9402087ff0252018c119835280d72c943a2402b81fa108c28784ed057a01942cb8b230db615f42d080570d46135c0588841040200aa033c59700ce2a3436485af0b4222ea033c4bf0075019600380e10076132c3ac80438086005e0d9801680b72a3437286730db2196c1ce889707920bac02d4061928608f202fc943011900de01b87b680bb045424a8181030e254c330405b86021bfc2548651066211cc0e08ace80a710b40c08adf0cc22a140df86530c9e1954357869f1562187452d84d9162206942c08497093209f413f8089010a14dc2398aa680a31efc3de87d5020a1e0a024c28d100d00ce2cd86da8053124403b40218f7a1f540248584801704542c240098606268a001c37f046a002408e8003000e00a2004c23503660382001c2350366000c293851d0a32002401080e30b5e1b24358800b08f50086001851f082e149c290851d0b12164411a83850042108c019836304a22b44070403380ce0ec41d9803301e6159423c845a8013000c28f84170a4e148428e8589046a153400485c70b8a0084211803380f607841d883b3145a0ae404a80cb08ee116a010c27104de254401d4009800614740614003846a18ac593852d07fa014c03d838506fe000c004806b05660254028842306262a0c017803301860082019c0670b56032c2ca825107660404019402181c616bc3638a5908aa2144334802080a308d4593800706fe00a60e380139086230432c87fc8013000c029805b0052002400382350a5a0e141b080e905720dfc03d83fd0a2e07e418280cb05120b6c21181c71366108c0b8845d0a1e0af406b81b500b20142004c23500a60ae40148a5100b614b413a800901ca0302004c23500a60ae4014805b00060dfc1c2807b089e004c004805d051227ec06c405d94a2017416c82a10771017621185c901de017a004c2350572294413a837f070a01ec29683fd071a113c02e800909ea108c07783b900bf06d402c8a23147226bc04f8a2a80bb03a402e82ef0306092202ec37f034603140ea84f903c2077c02e824102ed01762b4827706fe0e1410e805d091e01bc03981488027016c074823500a60ae40148a5104ea000c296837f070a01ec1fe8b270c560e34003858b0b1a16b402f801314ca07e453780cb050e0b6c01785cb020e13d40c94013857209dc1bf838500f6188c1b280cb05120b6c21185cb11ca071c27a8193084626a423d82550a36004a02fc5ad06ca0bba014c05b046a014c15c80030a5a0dfc1c2807b07fa2c9c315838d000e03841ac80e900be04d407a80f9005216ac030827505ae10c2030c35904c205bc1a2851105b229d202fc35900f6017c13080a505de032c1a28287046d017e1ac82750166018202dc23500b5000e11a837f164e0e34001805f0cda031c07d843480bf10e422e4003818e02dc11a8b27071a001c035800300be0d6431f845080bf0dfc1c2866d0846031c06483b70a2e143c0f186d108fe13dc0da805900be2752001c2350a5a014c1598b2700d6031c05b80c906fe0e1403d83fd0c560e3403280c104c201c41db80790422143c27b800280f3145c33640038846000c2664071818e03241898a83023603b40a285ab13c1019611a852d139a11d401d405f8c462a3c229405b964e19b2029c053056a1172029c2f904ba09bc11a827105e62c9c04082af00b612842a38053048e19b202dc05b08f2064202dc2350a5a0abc1bf845901020bcc17b83fd164e18ac02d858d126e00bc02f85ad01c205141a280d502d5017e04082f305ee01942e5805f08ee13ec19e40658b16170407980c703b20b1202dc235055e0dfc04082f305ee016c1b185c508ee078419e405b8a5a116404083fd0c56016c0b583b903ba0cda02dc52d08b20204315805b024a133a02dc0810a5a165449b834704ae0374211824100b206d40e3805193aa280c0cf89ae809f07941eb8924809700c42d840118b4e0042023c277008e136a00fc59b13fa160c4644019870a2e1c00380050a3a2e1c028835506f6007c03c8019075608bc1888a83051e016c1888a83045e14745c3804f00960284336404b89fa005c025404f851e013c095405b865e06e2027c0ff013619b200fcb8700a20d54158801f00ca046200cc35500a214741bd813b00f2) (ReplayFast.packedGroup 6 0x27a019c035007a0e3407f84d300a2166c01980a9018101462cd80f501aa02fc2d3805b077500f601f8035007a027c07a838d009f033c2cd807e807b01f401a859b007e1b4c3538ab1007a0e340278a430129013e07980a0807b00d42cd85d30c861b4c5588a8d0d7a0024227819901ae00f408d804f04ee2c4c57981c5072a01441c680a105ce089c1b78a55132e034c047846900c90146153838d0141013e2cd838d01420b3c585403d8b3616c432b86d315622a3433983930ca2294c1ad8083169a00f4141403f806a03dc058803f009e06641c680b30002054c05780a70b36005c546891f132e2ce4339839907361554051812100f60f32027c2e7071a02ca01fc0f7015e00cc05c4035806a0e0400380dc806b001c1c680df01b21fec3118393169a024a016c08d022a0202012cacb024a0c72000c035004a00b41bd8079000203f4081805d011900b60038035021e048c016837f011a01f40278094805b001c01a810f004a01e4091802d015a21640b6808a806b048c0818381005b055407e4029871a0252004c00701f2002401481c300a90026004805501da0c0c464810916761a3c080848900520fdc037845700d6035a014c4b90011006e003838d00e50026080800901f6006c076838d01ae005c03c842d000e01542a789950d5e2cec2e980910af200d200dc0070fea03ec06b859b002e153c08b400981f6035c02a80070012006c3fa80290189006e04a812700f2035c02a827b0b362cec5ae8b13028616c432186af0ce6195c0298a5f0a76039c074842f072a2c5c0118b350bad002600b802d01f6006c06b8055018a001c3fa83030a9e146c01f836b021205fc1c38009010a2854028402d81f6006c06b8055018a001c3fa827b005a1adc3328b1103020392029c54f002d00b606b80f300a9006e02a800701ae01e4029827b005a03c41c3801b012100b602a802d150a194c35780f380ea005a029c02d00f20154003809301e6041c029838701c103ee08980fa822f03ac4fb4113800e03e400b812b00f204b402a811f053a14cc03e85770e362cec13681130bba045a095c12b025b04c407d40e5870e0392095c00700e502f61c080fc80ab040402a8095024e03b4096807d0b3602f2071c07301ad00be24e802e817b0b9c095405586fe03f2028c05512b20142025c37f01c603d405e859b009602c2098c6d50009049604c8115015900be0178291090a152c08ec479053d01ce03e807301f102a605e80bf09a62d32002c37b000e02a40028007005a03e409288c8815300b408e837b0aee02a2096c37b01f902960528115012d04ae02b8b38805b1b540918387000e00b2086c0a5021a025a037c0850961004603780108077120c01d4121891a00ea051c48b00750146272805080ab13a402840278882014200ec055003a009a020c51d0145004605280d701ba004406c812101ae0374299806f014a1fec00b80ef0b4a04c448b804106aa037a033c59b00ce2422094c3c7002d049e00380f8824b0c0c18080ae810307a404040098012231202dc00900b5010e0048042805b00240164029801200a2033c00900cd01ce004807280ef002403b412380121dea010c0090041004e00480128243002440240eb801203aa01bc009006d043e004810e823f00240e340598012016208ec0090e1d046e004871282330024380410780121c2a082c0090e85040e00488c08203002447540ff8012208a07ec009108503ee00488e081f300243fe40f7801220ca07ac00910dd03ce00487ce81e300243f840ed80122292074c00910ad039e004872e81cb00243d840e380121eda070c0090f05037e00487ec81bb00243f540d980121fa206bc00911d103560048812819f00243f240c580121f7a061c0090f8d030600487e6817f002443840bd801223fa05dc009116d02e6004884e816f002447740b5801220ea059c0090f8502c6004884c815f002440740ad801220fa054c0090e41029e004871e814b002440440a180121efa04fc0091055026e004879e813300243cc409780121eea04ac0090fb1024e00487bc812300243c3408d80121eba045c0090f5101be004880900de1fea044c00901d6291a042c49b00a1020e1728a7881030f5c496407f951a16c438d86730cca0a5203ec00910c901e615e8050805b1ff408687ae804f00b4013813c80ab015450a406f8aa21fe2032c5ef00f1016e2a988e480af121c01d405180ae236a024c091034d010e427884d0aa2212a002c0070009010617389328067166c370805a8053166c2e986af00dd002602184228003000403f8064800301fc0048041001a0fdc33682bd140a0204003862300020e3416487ae800316ac01980090cda0af4020800d0172220c1fb8a050102001c0148381030a0b0c3d78115000201440828a94808319b41118081000e188c30381ed0f5d00ce070866d0006002447587d900661b5443240098b56108c47580090082000c3ec4041801202042d58007008220843fc87e306020e3416387b4808319b415e8a0511ca001c31185ab0b3a0af40208049104a021440c40498a3602fa020c54f057a001c03e8802801319b447280070c4616ac00487e9009201043fc407d81061fc2020c51b057a001c4cb87ed070e0dec3c38041060e1faa004c66d057a239400386230b5601f441088250a9e)) (q (ReplayFast.packedGroup 5 0x6c05a400d801a000a008c001001e06b4005c00f000616cc07c859b000a0dfc00080d70016113c1c68061009604245468551002a232c00f857711921af43728571042e03dc04c857f16820f14024400b800a01f400780030b6603e42cd837f151a1af400580b1016a010c02b856e8017000c2d980f90b362a34372839700150026003800f000616cc07c859b000a0dfc1c686c10b6200640464003801e001c008800300110046010800f00020dfc04b80b901f2008c09183790022004a011c00f01f20dfc05c8021021a15da008c0010b36004459f8493010a0efc02380d680430e340074013801202ea007c0070026003c04a80f90b36174c2ee8101002e00241e38a5500ae02ea00cc0b7006203f2009c00500f90046000830313810036002839700f900160028001001a017c004400d8262003402c80ef06be0224007c05f00010036000805f000a1b5400c80eb0012005c003800d05ee0bf41c3809d0021003600480eb00c6001400b8007001e00340ff83850586004603380b7019a0402006c00d000a0d7c1ee80090576031c06480010b5a147409b8373052216540858085093e00bc4e2806d00ed003e000800d0012018c002835f001e08140fb80cb002201bc085816f00710046004829f0099003e004800506be0f74125800f00122b740008b0b00822c8456481d0800b00140e4400d800212740974001824e00041bd80fd001a0c0c08182c7011900361c380008017005c02c8b548003040400081270022026c42c800b0025000600881270b360034000837f0b62195c0124001801a000408181270022008430580968043004400681270206166c2d8860b002a19e4322811901c20444011802d05ce2d340df82ab073e00ac02d808700f612042b9400d8022004c09381030002088c014859b062a00341fb8585004200f40524029823e049c0098103022a166c36d86990b62195c2f883f70019000600880290232049c00081530b3616c454686790d7a00cc0708035169900ce08f80298026049c081800b822a002c1fb813f0029004e008808d000e188c06b807d00260dfc02989970129006e02b89f68023006c1c68007017a00a41c0810100660ca404a80110606035c13d801700b2146c03a806906d61acc3588a870d521af456582250ae215bc4b182e9007602fc54f80aa807b2d7c0944029870204040cc802901ee0e3400380dd0002054c31180b3014e2a345a686730d7a00d601181bf002e034452a80db014600ec03d4029800e188c1c681010da61a9c01480c3002e01d40714029800e188c08080330052098c5a64033870200f4269803f006a0e340288033009e) (ReplayFast.packedGroup 2 0xe003c1c680110002003c005851d0012041400e800300e208c410c828b0a960474013806f0a1e011415c8a5d05e2145a001c005000616cc007837f006e03e42cd801713ae154c009800d0775004e00780030aa6004407c859b06fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17142 : (runProg 6 (evenMask 217) (s17142,get4 s17142 0) p17142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h84 h94 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u100 := (R u116 (R u114 (R u84 Z2708 84) 114) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s17142 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5393,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,(R Z7353 u28 28),Z797,Z797⟩,(R u114 Z1755 114),Z3413⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1044,Z2033,Z3647⟩,⟨⟨(R u65 Z428 65),Z5985,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1239 57),(R Z2450 u107 107),(R Z4113 u124 124)⟩,⟨⟨Z609,Z6900,Z609,Z609⟩,(R u126 (R u94 Z1536 94) 126),(R u57 Z2945 57),(R (R Z4901 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5477 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z7530 u28 28),Z859,Z859⟩,(R u44 Z1827 44),Z3469⟩,⟨⟨(R u7 Z304 7),(R (R Z5706 u100 100) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1079,(R u121 Z2126 121),Z3738⟩,⟨⟨Z476,Z6720,Z476,Z476⟩,(R u94 Z1319 94),(R u121 (R u114 Z2542 114) 121),(R Z4416 u124 124)⟩,⟨⟨Z663,Z6964,Z663,Z663⟩,Z1566,(R u57 Z3020 57),Z4990⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5554 u43 43) u107 107) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z7741 u28 28),Z917,Z917⟩,Z1911,Z3524⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5759 u43 43) u107 107) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),(R u44 Z2257 44),Z3830⟩,⟨⟨(R Z518 u43 43),Z6794,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1385,Z2758,(R (R (R Z4615 u43 43) u107 107) u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z7058 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1605,Z3256,Z5225⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5615 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u116 (R u84 Z1006 84) 116),(R (R (R Z1976 u104 104) u110 110) u118 118),Z3593⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5800 u43 43) u107 107) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),Z2339,Z3880⟩,⟨⟨Z557,(R Z6864 u104 104),Z557,Z557⟩,(R Z1443 u124 124),(R (R Z2872 u115 115) u120 120),(R Z4824 u124 124)⟩,⟨⟨(R u71 Z751 71),Z7195,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u1 Z1672 1),Z3351,(R (R Z5305 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5417 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z803,Z7416,Z803,Z803⟩,(R Z1760 u100 100),Z3425⟩,⟨⟨Z265,(R (R (R Z5679 u43 43) u100 100) u107 107),Z265,Z265⟩,Z1053,Z2044,Z3663⟩,⟨⟨Z440,(R Z6081 u104 104),Z440,Z440⟩,(R u121 Z1265 121),Z2454,Z4226⟩,⟨⟨Z631,Z6906,Z631,Z631⟩,(R u126 (R u94 Z1544 94) 126),(R u121 Z2955 121),Z4952⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5502 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z7596 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u44 Z1836 44),Z3489⟩,⟨⟨(R u7 Z312 7),(R Z5733 u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1100 u30 30) u54 54),(R u44 Z2151 44),Z3763⟩,⟨⟨Z482,(R Z6738 u28 28),Z482,Z482⟩,Z1341,(R u116 (R u114 Z2590 114) 116),(R (R (R Z4480 u43 43) u100 100) u107 107)⟩,⟨⟨Z679,(R Z6992 u28 28),Z679,Z679⟩,Z1584,(R u57 Z3033 57),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5579 u115 115) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z7775,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1921,Z3546⟩,⟨⟨(R u71 Z332 71),(R (R Z5780 u115 115) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R u44 Z2261 44),Z3859⟩,⟨⟨Z540,Z6818,Z540,Z540⟩,Z1390,(R (R Z2769 u118 118) u125 125),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z7072 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3260 u125 125) u128 128),(R (R (R Z5249 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5636 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u116 (R u84 Z1011 84) 116),(R u7 Z1987 7),Z3609⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5812 u43 43) u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,(R (R Z2346 u110 110) u125 125),Z3885⟩,⟨⟨Z577,Z6886,Z577,Z577⟩,(R (R Z1470 u30 30) u61 61),(R (R Z2876 u115 115) u120 120),(R Z4845 u100 100)⟩,⟨⟨Z774,Z7227,Z774,Z774⟩,(R u65 Z1695 65),Z3357,(R Z5325 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5431 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,Z7438,Z808,Z808⟩,(R Z1790 u43 43),Z3441⟩,⟨⟨Z270,(R (R Z5698 u100 100) u115 115),Z270,Z270⟩,Z1067,Z2055,Z3677⟩,⟨⟨Z456,Z6321,Z456,Z456⟩,(R u121 Z1276 121),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z4336 u43 43) u107 107)⟩,⟨⟨Z647,Z6920,Z647,Z647⟩,Z1553,(R u121 Z2962 121),Z4965⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5511,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z897 114),Z7659,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1894,Z3501⟩,⟨⟨(R u71 Z319 71),(R (R Z5745 u115 115) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1105,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3803⟩,⟨⟨Z488,(R Z6754 u28 28),Z488,Z488⟩,(R Z1363 u28 28),(R Z2635 u52 52),(R Z4548 u124 124)⟩,⟨⟨(R u94 Z686 94),(R Z7017 u104 104),(R u94 Z686 94),(R u94 Z686 94)⟩,Z1592,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z5040 u124 124)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5589 u43 43) u100 100) u107 107),Z87,Z87⟩,(R u84 Z948 84),Z1925,Z3566⟩,⟨⟨(R u7 Z337 7),Z5785,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1161 71),Z2310,Z3868⟩,⟨⟨(R Z545 u107 107),(R Z6840 u28 28),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u84 Z1422 84),Z2827,(R (R Z4742 u43 43) u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z7108 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1634 94),Z3319,(R (R Z5268 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5652 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u116 (R u84 Z1015 84) 116),(R u7 Z1996 7),Z3614⟩,⟨⟨(R u1 Z392 1),(R Z5833 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1207 u20 20),(R Z2427 u43 43),(R (R Z4016 u43 43) u107 107)⟩,⟨⟨Z584,Z6890,Z584,Z584⟩,(R u94 Z1481 94),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4859 u43 43) u107 107)⟩,⟨⟨Z783,(R Z7273 u104 104),Z783,Z783⟩,(R u65 Z1703 65),Z3375,(R Z5371 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5462 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z7454,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3451⟩,⟨⟨Z294,(R (R Z5702 u100 100) u120 120),Z294,Z294⟩,Z1074,(R u57 Z2102 57),Z3713⟩,⟨⟨Z462,Z6597,Z462,Z462⟩,(R (R Z1311 u28 28) u30 30),Z2507,(R (R Z4386 u43 43) u107 107)⟩,⟨⟨Z652,Z6934,Z652,Z652⟩,Z1558,(R u62 (R u57 Z2971 57) 62),(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5531 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z7704,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,Z1900,Z3517⟩,⟨⟨(R u71 Z324 71),(R (R Z5754 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1125 u118 118),(R u44 Z2253 44),Z3823⟩,⟨⟨Z493,(R Z6774 u104 104),Z493,Z493⟩,Z1373,(R (R Z2741 u54 54) u61 61),(R (R (R Z4603 u43 43) u107 107) u115 115)⟩,⟨⟨Z705,Z7054,Z705,Z705⟩,Z1601,(R (R Z3233 u61 61) u64 64),(R Z5055 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5608 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u116 (R u84 Z1000 84) 116),Z1957,Z3572⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5793 u43 43) u107 107) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R (R Z2319 u46 46) u61 61),Z3876⟩,⟨⟨(R u44 Z550 44),Z6849,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u84 Z1428 84),Z2836,(R (R Z4790 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z7158 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1644 94),Z3331,(R (R (R Z5283 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5661 u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1027,(R u71 Z2019 71),Z3619⟩,⟨⟨(R u65 Z421 65),(R (R Z5868 u115 115) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1220 84),Z2437,(R Z4076 u100 100)⟩,⟨⟨(R Z596 u108 108),Z6894,(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1499 u125 125),(R u57 Z2936 57),(R (R (R Z4873 u43 43) u107 107) u120 120)⟩,⟨⟨Z791,Z7296,Z791,Z791⟩,Z1723,Z3386,(R (R Z5386 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5395 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z7369,Z799,Z799⟩,Z1756,Z3415⟩,⟨⟨Z247,(R (R (R Z5676 u43 43) u100 100) u107 107),Z247,Z247⟩,Z1046,Z2036,Z3649⟩,⟨⟨(R u65 Z430 65),Z6029,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1242 57),Z2451,(R Z4116 u124 124)⟩,⟨⟨Z615,Z6901,Z615,Z615⟩,(R u126 (R u94 Z1539 94) 126),(R u57 Z2946 57),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5479 u43 43) u107 107) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z7538,Z864,Z864⟩,(R u44 Z1829 44),Z3470⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5720 u43 43) u107 107) u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1082,(R u121 Z2128 121),Z3739⟩,⟨⟨Z479,Z6724,Z479,Z479⟩,(R u94 Z1320 94),(R u121 Z2550 121),(R Z4464 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6972 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1574,(R u57 Z3022 57),(R (R (R Z4993 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5557 u43 43) u107 107) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R Z7749 u28 28) u104 104),Z935,Z935⟩,Z1914,Z3531⟩,⟨⟨(R u71 Z329 71),(R (R Z5760 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1139 7),(R u44 Z2258 44),Z3833⟩,⟨⟨(R Z519 u43 43),Z6795,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1386,Z2761,(R (R (R Z4616 u43 43) u107 107) u124 124)⟩,⟨⟨(R u7 Z716 7),Z7059,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1606,Z3257,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5618 u43 43) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1007 84),Z1977,Z3594⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5807 u43 43) u107 107) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1182,(R (R Z2342 u110 110) u125 125),Z3881⟩,⟨⟨(R u44 Z564 44),Z6868,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1447,(R (R Z2873 u115 115) u120 120),(R Z4836 u124 124)⟩,⟨⟨Z758,Z7203,Z758,Z758⟩,(R u65 Z1689 65),Z3352,(R Z5308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5419 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,Z7423,Z804,Z804⟩,Z1765,Z3427⟩,⟨⟨Z267,(R (R Z5688 u100 100) u115 115),Z267,Z267⟩,Z1056,Z2047,Z3665⟩,⟨⟨Z446,Z6125,Z446,Z446⟩,(R u121 Z1270 121),Z2463,(R Z4245 u124 124)⟩,⟨⟨Z632,Z6910,Z632,Z632⟩,(R u126 (R u94 Z1545 94) 126),(R u121 Z2956 121),Z4953⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5506 u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z7604,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1871,Z3491⟩,⟨⟨(R u7 Z316 7),(R Z5735 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1102 u30 30) u54 54),(R Z2161 u46 46),Z3787⟩,⟨⟨Z484,Z6741,Z484,Z484⟩,Z1352,(R u116 (R u114 Z2602 114) 116),(R Z4484 u100 100)⟩,⟨⟨Z680,(R Z7000 u28 28),Z680,Z680⟩,Z1585,(R u121 Z3057 121),(R (R (R Z5024 u43 43) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5582 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z7777 u104 104),Z943,Z943⟩,Z1922,Z3547⟩,⟨⟨(R u71 Z333 71),(R Z5782 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u7 Z1148 7),(R u44 Z2262 44),Z3860⟩,⟨⟨(R Z541 u107 107),Z6822,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1391,(R (R Z2770 u118 118) u125 125),(R Z4716 u124 124)⟩,⟨⟨(R u7 Z723 7),Z7073,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1630 u30 30) u64 64),(R (R Z3261 u125 125) u128 128),(R (R Z5255 u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5645 u115 115) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u116 (R u84 Z1012 84) 116),(R u7 Z1990 7),Z3610⟩,⟨⟨(R Z386 u104 104),(R (R (R (R Z5814 u43 43) u107 107) u120 120) u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1202,(R Z2347 u125 125),Z3886⟩,⟨⟨Z578,Z6887,Z578,Z578⟩,(R (R Z1472 u30 30) u61 61),(R Z2877 u115 115),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z777,Z7231,Z777,Z777⟩,(R u65 Z1698 65),Z3359,(R Z5338 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5441 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,Z7443,Z810,Z810⟩,(R Z1791 u43 43),Z3443⟩,⟨⟨Z272,(R (R (R Z5699 u100 100) u115 115) u120 120),Z272,Z272⟩,Z1070,Z2083,Z3691⟩,⟨⟨Z457,Z6489,Z457,Z457⟩,(R u121 Z1277 121),(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z4361 u124 124)⟩,⟨⟨Z649,(R Z6922 u28 28),Z649,Z649⟩,Z1554,(R u121 Z2963 121),Z4966⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5519 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z899 114),(R Z7688 u28 28),(R u114 Z899 114),(R u114 Z899 114)⟩,Z1897,Z3503⟩,⟨⟨(R u71 Z320 71),(R Z5748 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1110 94),(R (R Z2186 u108 108) u122 122),Z3805⟩,⟨⟨Z489,Z6757,Z489,Z489⟩,(R Z1364 u28 28),Z2719,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨Z689,Z7037,Z689,Z689⟩,Z1597,Z3211,(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5596 u100 100) u124 124),Z88,Z88⟩,Z954,Z1931,Z3568⟩,⟨⟨(R u7 Z338 7),(R (R Z5786 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1163 71),Z2313,Z3873⟩,⟨⟨Z546,(R Z6841 u28 28),Z546,Z546⟩,Z1423,Z2830,(R Z4749 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z7118 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1637,Z3321,(R Z5272 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5654 u43 43) u100 100) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u116 (R u84 Z1016 84) 116),(R u7 Z1997 7),Z3615⟩,⟨⟨(R u1 Z398 1),(R (R Z5850 u120 120) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1209 84),Z2429,Z4022⟩,⟨⟨Z593,(R Z6891 u28 28),Z593,Z593⟩,Z1484,(R (R Z2902 u54 54) u64 64),Z4861⟩,⟨⟨Z785,Z7293,Z785,Z785⟩,(R u65 Z1704 65),Z3382,(R Z5380 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z7461,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u44 Z1820 44),Z3454⟩,⟨⟨Z295,(R (R Z5703 u100 100) u124 124),Z295,Z295⟩,Z1075,(R u121 Z2115 121),Z3715⟩,⟨⟨Z469,Z6713,Z469,Z469⟩,(R Z1312 u28 28),(R u57 Z2518 57),(R (R Z4388 u43 43) u107 107)⟩,⟨⟨Z653,(R Z6936 u28 28),Z653,Z653⟩,Z1559,(R u62 (R u57 Z2972 57) 62),Z4978⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5540 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z7713 u104 104),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,Z1902,Z3519⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5756 u43 43) u107 107) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1129,(R u44 Z2254 44),Z3824⟩,⟨⟨Z499,Z6782,Z499,Z499⟩,Z1375,(R (R Z2743 u54 54) u61 61),(R (R (R Z4604 u43 43) u107 107) u115 115)⟩,⟨⟨(R u7 Z707 7),Z7055,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1602,(R (R Z3234 u61 61) u64 64),(R Z5056 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5612 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1001 84),(R (R (R Z1971 u104 104) u110 110) u118 118),Z3575⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5794 u43 43) u107 107) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R (R Z2320 u46 46) u61 61),Z3877⟩,⟨⟨Z551,Z6856,Z551,Z551⟩,(R u84 Z1431 84),Z2851,(R Z4797 u124 124)⟩,⟨⟨(R u71 Z746 71),Z7173,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1646 94),Z3333,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5662 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1032,(R u71 Z2021 71),Z3620⟩,⟨⟨(R u65 Z422 65),(R (R Z5869 u120 120) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1222,Z2443,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R Z597 u108 108),Z6895,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u126 (R u94 Z1530 94) 126),(R u57 Z2939 57),(R (R (R Z4874 u43 43) u107 107) u124 124)⟩,⟨⟨Z794,(R Z7297 u28 28),Z794,Z794⟩,Z1743,Z3388,(R (R (R Z5387 u43 43) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5413 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,(R Z7378 u104 104),Z801,Z801⟩,(R u114 Z1757 114),Z3422⟩,⟨⟨Z262,(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),Z262,Z262⟩,Z1049,Z2041,Z3651⟩,⟨⟨(R u65 Z431 65),Z6041,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1245 57),(R Z2452 u107 107),(R Z4208 u100 100)⟩,⟨⟨Z620,Z6903,Z620,Z620⟩,(R u126 (R u94 Z1541 94) 126),(R u57 Z2947 57),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5486 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z869,(R Z7547 u104 104),Z869,Z869⟩,Z1831,Z3471⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5723 u43 43) u107 107) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1088,(R Z2131 u107 107),Z3756⟩,⟨⟨Z480,(R Z6726 u104 104),Z480,Z480⟩,(R u94 Z1326 94),(R u121 Z2551 121),(R Z4472 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6976,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1577,(R u57 Z3029 57),(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5558 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R Z7760 u28 28) u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1919,Z3534⟩,⟨⟨(R u71 Z330 71),(R Z5772 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),(R u44 Z2259 44),Z3854⟩,⟨⟨Z522,Z6799,Z522,Z522⟩,Z1388,(R (R Z2766 u118 118) u125 125),(R (R Z4620 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),Z7070,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1614,(R (R Z3258 u125 125) u128 128),Z5237⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5623 u43 43) u107 107) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u116 (R u84 Z1009 84) 116),(R u7 Z1981 7),Z3596⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5809 u43 43) u107 107) u115 115) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1191,(R (R Z2344 u110 110) u125 125),Z3882⟩,⟨⟨Z573,Z6884,Z573,Z573⟩,Z1461,(R (R Z2874 u115 115) u120 120),(R (R (R Z4840 u43 43) u100 100) u107 107)⟩,⟨⟨Z770,Z7204,Z770,Z770⟩,(R u65 Z1692 65),Z3353,(R (R Z5310 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5421,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z805,Z7427,Z805,Z805⟩,(R Z1787 u43 43),Z3428⟩,⟨⟨Z268,(R (R Z5691 u100 100) u124 124),Z268,Z268⟩,Z1058,Z2049,Z3670⟩,⟨⟨Z452,Z6189,Z452,Z452⟩,(R u121 Z1271 121),(R u44 Z2472 44),(R Z4248 u124 124)⟩,⟨⟨Z644,Z6917,Z644,Z644⟩,(R u126 (R u94 Z1546 94) 126),(R u121 Z2957 121),Z4956⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5508 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z7613 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1879,Z3498⟩,⟨⟨(R u7 Z317 7),(R Z5736 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1103,Z2171,Z3789⟩,⟨⟨Z486,(R Z6743 u104 104),Z486,Z486⟩,Z1358,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4500 u100 100)⟩,⟨⟨(R u94 Z681 94),Z7002,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1586,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z5026 u43 43) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5584 u120 120) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z7781,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1923,Z3550⟩,⟨⟨Z334,(R Z5783 u120 120),Z334,Z334⟩,(R u7 Z1149 7),(R u44 (R Z2267 u43 43) 44),Z3861⟩,⟨⟨(R Z543 u107 107),Z6830,(R Z543 u107 107),(R Z543 u107 107)⟩,Z1392,Z2825,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u7 Z725 7),Z7075,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3263 u125 125),(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5648 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1013 84),(R u7 Z1992 7),Z3611⟩,⟨⟨Z387,(R (R (R Z5815 u43 43) u107 107) u120 120),Z387,Z387⟩,(R Z1203 u20 20),Z2401,(R Z3927 u100 100)⟩,⟨⟨Z580,Z6888,Z580,Z580⟩,(R u94 Z1475 94),Z2888,(R (R Z4850 u43 43) u107 107)⟩,⟨⟨Z779,Z7241,Z779,Z779⟩,(R u65 Z1700 65),Z3372,(R Z5350 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5452 u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z7444 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1813 u100 100) u107 107),Z3445⟩,⟨⟨Z289,(R (R (R Z5700 u100 100) u115 115) u124 124),Z289,Z289⟩,Z1072,(R u57 Z2089 57),Z3696⟩,⟨⟨Z459,Z6497,Z459,Z459⟩,Z1288,(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z4364 u124 124)⟩,⟨⟨Z650,Z6923,Z650,Z650⟩,Z1555,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z7696 u28 28),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,Z1898,Z3505⟩,⟨⟨(R u71 Z321 71),(R (R Z5750 u120 120) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1116 94),(R (R Z2187 u110 110) u122 122),Z3806⟩,⟨⟨Z491,(R Z6759 u104 104),Z491,Z491⟩,Z1370,Z2735,(R (R Z4590 u43 43) u107 107)⟩,⟨⟨(R u94 Z690 94),Z7042,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1598,Z3231,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5597 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z969 u115 115),Z1937,Z3569⟩,⟨⟨(R u7 Z339 7),(R Z5787 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R (R Z2316 u46 46) u61 61),Z3874⟩,⟨⟨Z547,(R (R Z6843 u28 28) u104 104),Z547,Z547⟩,(R u84 Z1425 84),Z2831,(R (R Z4775 u43 43) u107 107)⟩,⟨⟨(R u71 Z740 71),Z7144,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1638,Z3322,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5658 u100 100) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 Z1017 84),(R u71 Z2016 71),Z3616⟩,⟨⟨(R u65 Z415 65),(R (R Z5864 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1213 84),Z2430,Z4036⟩,⟨⟨(R Z594 u108 108),Z6892,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1485,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4866 u124 124)⟩,⟨⟨Z788,Z7294,Z788,Z788⟩,Z1706,Z3384,(R (R Z5383 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5471 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z7463 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u44 Z1823 44),Z3456⟩,⟨⟨Z297,(R Z5704 u100 100),Z297,Z297⟩,Z1076,(R u121 Z2117 121),Z3732⟩,⟨⟨Z470,Z6717,Z470,Z470⟩,(R (R Z1314 u28 28) u30 30),(R u121 (R u114 Z2538 114) 121),Z4408⟩,⟨⟨Z654,Z6937,Z654,Z654⟩,Z1560,Z3018,(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5542 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 Z909 114),(R (R Z7736 u28 28) u104 104),(R u114 Z909 114),(R u114 Z909 114)⟩,Z1903,Z3521⟩,⟨⟨(R u71 Z326 71),(R (R Z5757 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u7 Z1132 7),(R u44 Z2255 44),Z3827⟩,⟨⟨Z514,(R Z6783 u28 28),Z514,Z514⟩,Z1377,(R (R Z2744 u54 54) u61 61),(R (R (R Z4613 u43 43) u107 107) u124 124)⟩,⟨⟨(R u7 Z710 7),Z7056,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1603,Z3254,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1003 84) 116),(R (R (R Z1974 u104 104) u110 110) u118 118),Z3589⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5797 u43 43) u107 107) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),Z2332,Z3878⟩,⟨⟨(R u44 Z553 44),(R Z6858 u104 104),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u84 Z1434 84),Z2865,(R Z4811 u124 124)⟩,⟨⟨(R u71 Z748 71),Z7191,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1657 u128 128),Z3335,(R Z5295 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1038,(R u71 Z2022 71),Z3642⟩,⟨⟨(R u65 Z424 65),(R Z5871 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1225 84),(R Z2448 u107 107),(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R Z598 u108 108),(R Z6896 u104 104),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u126 (R u94 Z1533 94) 126),(R u57 Z2940 57),(R Z4887 u124 124)⟩,⟨⟨Z795,Z7298,Z795,Z795⟩,(R u114 Z1744 114),Z3390,(R (R (R Z5388 u43 43) u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5415 u120 120) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,Z7404,Z802,Z802⟩,(R u114 Z1758 114),Z3424⟩,⟨⟨Z263,(R (R (R (R Z5678 u43 43) u100 100) u107 107) u124 124),Z263,Z263⟩,Z1050,Z2042,Z3661⟩,⟨⟨Z436,Z6057,Z436,Z436⟩,(R u57 Z1248 57),(R Z2453 u107 107),(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z625,Z6905,Z625,Z625⟩,(R u126 (R u94 Z1542 94) 126),(R (R u57 Z2948 57) u61 61),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5501 u115 115) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z881,Z7579,Z881,Z881⟩,(R u44 Z1833 44),Z3472⟩,⟨⟨(R u7 Z309 7),(R Z5730 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1098 u30 30) u54 54),Z2136,Z3757⟩,⟨⟨Z481,Z6737,Z481,Z481⟩,(R Z1338 u122 122),(R u116 (R u114 Z2589 114) 116),(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6985,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1579,(R u57 Z3031 57),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5564 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R Z7762 u28 28) u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1920,Z3545⟩,⟨⟨(R u71 Z331 71),(R Z5779 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1143 7),(R u44 Z2260 44),Z3858⟩,⟨⟨Z525,Z6811,Z525,Z525⟩,Z1389,(R (R Z2767 u118 118) u125 125),(R Z4644 u124 124)⟩,⟨⟨(R u7 Z720 7),Z7071,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3259 u125 125) u128 128),(R Z5245 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z5630 u124 124),Z163,Z163⟩,(R u84 Z1010 84),(R u7 Z1984 7),Z3606⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5810 u43 43) u107 107) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1197,(R (R Z2345 u110 110) u125 125),Z3884⟩,⟨⟨Z574,Z6885,Z574,Z574⟩,(R (R Z1469 u30 30) u61 61),(R Z2875 u120 120),(R Z4841 u100 100)⟩,⟨⟨Z771,Z7208,Z771,Z771⟩,(R u65 Z1694 65),Z3355,(R Z5312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5429 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z807,Z7437,Z807,Z807⟩,Z1788,Z3430⟩,⟨⟨Z269,(R Z5692 u100 100),Z269,Z269⟩,Z1062,Z2053,Z3675⟩,⟨⟨Z453,Z6305,Z453,Z453⟩,(R u121 Z1274 121),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z4308 u124 124)⟩,⟨⟨Z646,Z6919,Z646,Z646⟩,(R u94 Z1547 94),(R u121 Z2961 121),(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5509 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z7651 u28 28),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,Z1885,Z3500⟩,⟨⟨(R u71 Z318 71),Z5737,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u94 Z1104 94),(R (R (R Z2183 u108 108) u110 110) u122 122),Z3801⟩,⟨⟨Z487,Z6753,Z487,Z487⟩,Z1359,Z2632,(R Z4545 u124 124)⟩,⟨⟨(R u94 Z684 94),Z7008,(R u94 Z684 94),(R u94 Z684 94)⟩,Z1591,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5027 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5586 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R Z7798 u104 104),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1924,Z3563⟩,⟨⟨(R u7 Z336 7),(R Z5784 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1158 71),Z2295,Z3866⟩,⟨⟨(R Z544 u107 107),Z6832,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1393,Z2826,(R Z4732 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z7085 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1633 94),Z3318,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5650 u120 120) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u116 (R u84 Z1014 84) 116),(R u7 Z1995 7),Z3613⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5816 u43 43) u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1205 u20 20),Z2404,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨Z583,Z6889,Z583,Z583⟩,(R u94 Z1476 94),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4857 u124 124)⟩,⟨⟨Z780,(R Z7250 u28 28),Z780,Z780⟩,(R u65 Z1701 65),Z3373,(R (R (R Z5354 u43 43) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5453 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z7446 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3446⟩,⟨⟨Z293,(R (R Z5701 u100 100) u115 115),Z293,Z293⟩,Z1073,(R u57 Z2100 57),Z3710⟩,⟨⟨Z461,(R Z6565 u28 28),Z461,Z461⟩,(R (R Z1310 u28 28) u30 30),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z4376 u100 100)⟩,⟨⟨Z651,Z6925,Z651,Z651⟩,Z1557,(R u62 (R u57 Z2966 57) 62),(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5530 u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z7698,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1899,Z3506⟩,⟨⟨(R u71 Z322 71),(R Z5752 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1119 94),(R (R (R Z2188 u108 108) u110 110) u122 122),Z3809⟩,⟨⟨Z492,Z6772,Z492,Z492⟩,Z1372,(R (R Z2740 u54 54) u61 61),(R (R Z4594 u43 43) u107 107)⟩,⟨⟨(R u94 Z692 94),(R Z7043 u28 28),(R u94 Z692 94),(R u94 Z692 94)⟩,Z1600,(R (R Z3232 u61 61) u64 64),(R (R Z5054 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5606 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z998 84),(R (R Z1945 u46 46) u54 54),Z3570⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5791 u43 43) u107 107) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),(R (R Z2318 u46 46) u61 61),Z3875⟩,⟨⟨Z548,(R Z6847 u28 28),Z548,Z548⟩,Z1426,Z2832,(R Z4782 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z7153 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1640,Z3326,Z5276⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5660 u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1023,(R u71 Z2018 71),Z3617⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1219 84),Z2435,(R Z4044 u124 124)⟩,⟨⟨(R Z595 u108 108),Z6893,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1487,(R u57 Z2935 57),(R (R Z4869 u43 43) u107 107)⟩,⟨⟨Z790,Z7295,Z790,Z790⟩,Z1712,Z3385,(R (R (R Z5385 u43 43) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5476 u43 43) u107 107) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z7469 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1825,Z3458⟩,⟨⟨Z298,(R (R (R Z5705 u100 100) u120 120) u124 124),Z298,Z298⟩,Z1077,(R u121 Z2119 121),Z3733⟩,⟨⟨Z473,Z6719,Z473,Z473⟩,(R u94 Z1315 94),(R u121 (R u114 Z2541 114) 121),(R Z4413 u124 124)⟩,⟨⟨Z657,Z6939,Z657,Z657⟩,Z1562,(R u57 Z3019 57),(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5549 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z910 114),(R Z7740 u28 28),(R u114 Z910 114),(R u114 Z910 114)⟩,Z1905,Z3522⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5758 u43 43) u107 107) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R u44 Z2256 44),Z3829⟩,⟨⟨(R Z515 u43 43),Z6786,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1378,Z2757,(R (R (R Z4614 u43 43) u107 107) u124 124)⟩,⟨⟨(R u7 Z713 7),Z7057,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1604,Z3255,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5614 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1005 84) 116),(R (R Z1975 u110 110) u118 118),Z3591⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5799 u43 43) u107 107) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),Z2336,Z3879⟩,⟨⟨(R u44 Z555 44),Z6863,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u84 Z1437 84),Z2866,(R Z4814 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z7192 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u1 Z1666 1),Z3341,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1041,(R u71 Z2023 71),Z3645⟩,⟨⟨(R u65 Z427 65),(R (R Z5872 u120 120) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1232 u120 120),(R Z2449 u107 107),Z4094⟩,⟨⟨Z599,Z6898,Z599,Z599⟩,(R u126 (R u94 Z1535 94) 126),(R u57 Z2941 57),(R (R Z4896 u115 115) u124 124)⟩,⟨⟨Z796,Z7300,Z796,Z796⟩,(R u114 Z1746 114),Z3412,(R (R Z5389 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17142 ok17142)
