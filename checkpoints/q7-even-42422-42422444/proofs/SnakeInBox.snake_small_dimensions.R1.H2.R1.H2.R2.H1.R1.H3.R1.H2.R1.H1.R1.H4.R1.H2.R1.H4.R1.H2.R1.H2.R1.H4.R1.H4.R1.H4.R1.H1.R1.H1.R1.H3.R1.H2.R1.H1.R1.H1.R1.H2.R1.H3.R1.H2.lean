import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 720660612706942996) (lf 90117)) (node (lf 15369347237) (lf 1116994970222805020) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 9150449853951027707962) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1130525561388253192) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 963872584167505978) (lf 111061412544586) (lf 42334217805837)) (node (lf 97318390292621) (lf 8043618180232095678508) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 8412670166292385923136) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 134700241453078) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 1116976278524887064) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 9150449850652492824628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 109959619362888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 1130514568285077542) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 112160387203096) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248559265) (lf 8412580088802280210486) (lf 17248559265) (lf 17248559265)) (node (lf 123710025162911) (lf 117656200757334) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408193) (lf 720652915320127496) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 94567328481308) (lf 747678907909849108) (lf 1335435)) (node (lf 15503581351) (lf 13422362652) (lf 15503581351) (lf 15503581351)) (node (lf 50033081278531) (lf 918836587021303866) (lf 50033081278531) (lf 50033081278531)) (node (lf 136904835899593) (lf 1130496974353940492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044590002182) (lf 105562445267008) (lf 1071950177185234986) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 918828890439909420) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 123158187999296) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781975) (lf 137999044771866) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 7896017195049270280216) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953510069) (lf 7896161325630509187124) (lf 12953510069) (lf 12953510069)) (node (lf 66526426865689) (lf 1008918475173527628) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408153) (lf 138000118513706) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 8265123213309972791320) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 8412634131997808754742) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 1026943867457142880) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424597) (lf 8191237149027105013768) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 954857688331354156) (lf 87970997272598) (lf 9463472261)) (node (lf 1351817) (lf 14362001436) (lf 1351817) (lf 1351817)) (node (lf 5167996997) (lf 9150566947541339553850) (lf 5167996997) (lf 5167996997)) (node (lf 630829) (lf 1103472078591655956) (lf 630829) (lf 630829))) (node (node (lf 3288473609) (lf 14630469643) (lf 1071971067906162768) (lf 3288473609)) (node (lf 1369121227842879504) (lf 9150611975841031946284) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 918844282260521032) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 138002266587210) (lf 2056413) (lf 2056413))) (node (node (lf 963870386419859607) (lf 100065759117336) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1531963) (lf 8486511179185817124916) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 117661971955796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 1130534360165761072) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454609) (lf 83571340296216) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 8265123229802647207990) (lf 125907571875973) (lf 125907571875973)) (node (lf 1035953273856082082) (lf 136354877866086) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408225) (lf 7453151215494289850380) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 12080734260) (lf 6493992588950267789338) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 868380) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989720716) (lf 12483280954) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 679987) (lf 1103512760522489876) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 819754096684089396) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 963880279876485192) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 1103489671851704356) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362559519) (lf 7527109351664846848054) (lf 4362559519) (lf 4362559519)) (node (lf 53332690034719) (lf 136353669906516) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260721) (lf 1130525566220091472) (lf 3260721) (lf 3260721))) (node (node (lf 11476983971) (lf 864791188308672540) (lf 11476983971) (lf 11476983971)) (node (lf 15503843523) (lf 1035927978309894198) (lf 15503843523) (lf 15503843523)) (node (lf 1099004218327990436) (lf 1103472077786349576) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 6494019602851450667020) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 693635712381304852) (lf 286727)) (node (lf 125906229502117) (lf 954868679756480540) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 109963645616186) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 1130534357481406472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 102261695397899) (lf 127554087092312) (lf 112711552868493)) (node (lf 103915728511117) (lf 864785693569187884) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 954868682575216704) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 1130531059885998102) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 7895981166252251250712) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 7896107282434980642868) (lf 12148056213) (lf 12148056213)) (node (lf 48934106603545) (lf 8043735291414593568844) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 137999850078246) (lf 3162383) (lf 3162383))) (node (node (lf 981886983952621706) (lf 8265096191712208519192) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1614019) (lf 864791192469504054) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 8412724223781565628506) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 8781316786604770230280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 116557561364508) (lf 882786896731209748) (lf 1597603)) (node (lf 1035927981531652258) (lf 13690830876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 116560715481146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 1130514566540247052) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 13690830859) (lf 936856480538820676) (lf 1695889)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 125357211287616) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 1130534358689366042) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 810731502924365848) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953510041) (lf 8486457135990288580660) (lf 12953510041) (lf 12953510041)) (node (lf 66526426767385) (lf 1026932873683042380) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 1130534359763107882) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 981868290106933272) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 918834387998048310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 15033253984) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178841) (lf 8191291192222633558024) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 1026915282369413164) (lf 765694405930991638) (lf 10000375941)) (node (lf 15637815433) (lf 14630469660) (lf 15637815433) (lf 15637815433)) (node (lf 5436448781) (lf 9150593969139103825978) (lf 5436448781) (lf 5436448781)) (node (lf 13503516619794991923246) (lf 1103478675661520916) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 15033524320) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 1116987273641803820) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 8265096218100487585864) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 16845635672) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 7527109335172172431384) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126003273486450858) (lf 8486529193584326639668) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224362949183415074970) (lf 981901275455766612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 134703328460868) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079184) (lf 11543085084) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 981884782781349942) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806309) (lf 136347898544234) (lf 6778806309) (lf 6778806309)) (node (lf 3539297) (lf 8559955859918876213260) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205143287027277830) (lf 864791193341919286) (lf 792718202718519322) (lf 9740205143287027277830)) (node (lf 837764100167843978) (lf 7527082324569524437036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 8043681241621995257920) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 137999447932950) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 136348771008632) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 8043618184630142189620) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 981894678385999944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 134701180977188) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 864774699795087384) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523358263) (lf 8264979114614571089974) (lf 8523358263) (lf 8523358263)) (node (lf 52232909938767) (lf 119861129461846) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 134705073340504) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 100062672109596) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 136351656640566) (lf 126457663258818) (lf 126457663258818)) (node (lf 13208400242012188368994) (lf 1103475376321282056) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3359091) (lf 8781559983183671934988) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 83572212072472) (lf 909815095591780372) (lf 548883)) (node (lf 10846928735012479320070) (lf 1026926274868150300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012041) (lf 7896125300132025040954) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760200) (lf 1130488178260787212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046280383705464964) (lf 12483387450) (lf 999889283538681892) (lf 7527046280383705464964)) (node (lf 846773498580123788) (lf 900814490588217388) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396576851988690042896) (lf 117660629778496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 1130493676758532122) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 9150359763266782461976) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 9150485879449511854132) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882121) (lf 954875279644983372) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1103512761730449446) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 9150539907251877609496) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 1004422578034032798) (lf 1026940570264436826) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244363) (lf 936836692550746120) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 7113768967) (lf 999880487445659668) (lf 1409359877)) (node (lf 1450151) (lf 981901273039798300) (lf 1450151) (lf 1450151)) (node (lf 8043708269824413548682) (lf 8412679170193105797178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 1130525561656688652) (lf 7181262891) (lf 7181262891))) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1044942872669519940) (lf 1433759)) (node (lf 16040468655) (lf 8412679162496524402732) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 12885770304) (lf 1728595) (lf 1728595)) (node (lf 206716307046488) (lf 137999850668070) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118208171548823) (lf 6863008534118911098904) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711606425) (lf 8265105214304626065460) (lf 16711606425) (lf 16711606425)) (node (lf 52232909840411) (lf 13691076684) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 1103496269726875696) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 116560447045686) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 126459138850916) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 5534689831825006821388) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 94567329153068) (lf 999881586957287446) (lf 13221666949)) (node (lf 32438747504683) (lf 123152416636956) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301381) (lf 9150611983537613340730) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902830) (lf 1130514567077117972) (lf 16040902830) (lf 16040902830))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 6863008549512073887796) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 9150539933640156676168) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058959936684220) (lf 138004279853160) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1261056275853262856) (lf 8412553050711841521688) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1126002723126591642) (lf 126455917625396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 9150593983432754987092) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 1130517869235929162) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 918833285130780700) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134550210374361710628) (lf 1103463281693196296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3228009) (lf 6051225687487578062860) (lf 3228009) (lf 3228009)))) (node (node (node (lf 221195) (lf 100064887128118) (lf 1071941381092212762) (lf 221195)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 7822338327135587500096) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130494776001740822) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 900803493189877784) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 837768495193604148) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315822162) (lf 9150593976835685220424) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3383707) (lf 1103512761596231716) (lf 3383707) (lf 3383707))) (node (node (lf 32437539397651) (lf 8265042148516679974936) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523309087) (lf 102266795671606) (lf 8523309087) (lf 8523309087)) (node (lf 69825364418639) (lf 1008923971389489238) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 138004682096728) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275589) (lf 864793387331960860) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 7527136375461634375738) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 1103489669972656136) (lf 128108608643239) (lf 128108608643239)) (node (lf 3252619) (lf 1044912086343942156) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 837753102903230488) (lf 1071944682177413140) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 105561572507676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249731208) (lf 8486421110491804434490) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257893) (lf 1130493675819008012) (lf 15638257893) (lf 15638257893))) (node (node (lf 385041) (lf 102263037575175) (lf 999890383050309670) (lf 385041)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 9150566950839874437184) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 1103489671180615706) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230218758660702340) (lf 7084360455804573614104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282290327) (lf 8412634130898297126964) (lf 12282290327) (lf 12282290327)) (node (lf 66526963769429) (lf 981896877409255500) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 1103489672254357546) (lf 3227927) (lf 3227927))) (node (node (lf 156132597465100) (lf 963853890255241240) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 9150485880549023481910) (lf 15235375299) (lf 15235375299)) (node (lf 193520556818520) (lf 119855224012890) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244369) (lf 765686709349597192) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 9329164316) (lf 6272586621870053474326) (lf 4630618117)) (node (lf 1908903) (lf 14227767324) (lf 1908903) (lf 1908903)) (node (lf 1679437) (lf 8265123232001670463546) (lf 1679437) (lf 1679437)) (node (lf 876621) (lf 1103464382010146836) (lf 876621) (lf 876621))) (node (node (lf 1187857) (lf 14362001419) (lf 1071967769371279434) (lf 1187857)) (node (lf 1071953480082866342) (lf 123156845821996) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430150867) (lf 12885934144) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284712) (lf 138000521756720) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118209782210711) (lf 8264961083723387158552) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581209) (lf 8412697181293080428596) (lf 1581209) (lf 1581209)) (node (lf 1558295504352788506) (lf 13691240524) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 1130525564072607792) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954585) (lf 1026904286380720152) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840344261) (lf 8486466144289054965814) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 136354743648356) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 6124985642184786214924) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 981883684142137396) (lf 765699907918315546) (lf 319495)) (node (lf 90068884532267570048622602) (lf 15301640220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990906280989769924) (lf 12483117114) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131407076245678) (lf 1103503964429336596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027202705) (lf 136348770959466) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8264961099116549947444) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 8412679177889687191624) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 1103475378200330276) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893333) (lf 837753102030815256) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 12080627764) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1026937271729553492) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 1103509465611436106) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 12080021532) (lf 11208532131) (lf 11208532131)) (node (lf 15503794371) (lf 9150611981338590085174) (lf 15503794371) (lf 15503794371)) (node (lf 128108474179749) (lf 1103466580228128776) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539307) (lf 765699906978791436) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1269899) (lf 864793392365174842) (lf 91270203244582) (lf 1269899)) (node (lf 3288702989) (lf 100067101294636) (lf 3288702989) (lf 3288702989)) (node (lf 1695947) (lf 918839884214009920) (lf 1695947) (lf 1695947)) (node (lf 2056403) (lf 1103489670912180246) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 1026904284635299864) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 8043645206227906461748) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 9150611991234194735176) (lf 14430134423) (lf 14430134423)) (node (lf 3260681) (lf 1103478676869480486) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 9150485864056349065240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 125358687682646) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244351) (lf 1130534363252768862) (lf 3244351) (lf 3244351))) (node (node (lf 15369281699) (lf 981886979388424220) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745221) (lf 8265006138411358617658) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1130517864806744072) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 6272568606372032331796) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 6051225691885624573972) (lf 155653)) (node (lf 15369412773) (lf 102263037575196) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 864793391492759610) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1103509461182251016) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 981886982677020730) (lf 114359947427920) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 837764095804915756) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 954868681233039424) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 1103503964563554326) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 83571339657240) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347742228) (lf 864790092957876276) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348821) (lf 136352864600136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 1103496269055787046) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 9150503878454858579992) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620096835744) (lf 864791191127326774) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 122610245099727) (lf 136353804124246) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440961) (lf 630578720528236552) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 98965375057948) (lf 6494019607249497178132) (lf 1597579)) (node (lf 15503646887) (lf 109959619084316) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 8043735281518988918842) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016101) (lf 1103478675124649996) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187979) (lf 12885426187) (lf 909823887658270768) (lf 1187979)) (node (lf 385067) (lf 7896161321232462676012) (lf 385067) (lf 385067)) (node (lf 123709085556881) (lf 9150593972437638709312) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 1130525562596212762) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 8043591147639215128600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499317) (lf 8043735278220454035508) (lf 1499317) (lf 1499317)) (node (lf 66526963769417) (lf 1026932872340865100) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424537) (lf 1130525563669954602) (lf 3424537) (lf 3424537))) (node (node (lf 253975) (lf 8412697165899917639704) (lf 253975) (lf 253975)) (node (lf 55531042054213) (lf 8486421108292781178934) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 125359358771296) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490133) (lf 8560172030501967134728) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 963864887586111532) (lf 1044923084547358742) (lf 10000343173)) (node (lf 1908901) (lf 1117010363385823260) (lf 1908901) (lf 1908901)) (node (lf 42336231399437) (lf 981886981804605498) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1103473178103300116) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 14630871130) (lf 8560289163674697580624) (lf 5435957257)) (node (lf 1369129474381430800) (lf 1026915281496997932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134467) (lf 112163608428616) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 134704134357072) (lf 2056381) (lf 2056381))) (node (node (lf 963870386419851410) (lf 819738703521300504) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3959840811) (lf 123157382692916) (lf 3959840811) (lf 3959840811)) (node (lf 9224371956933029675210) (lf 9150548947436481200212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309861) (lf 1103492972534120516) (lf 3309861) (lf 3309861))) (node (node (lf 864779649745617040) (lf 136349643374616) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377247941) (lf 8486484158687564480566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 15436071014) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 7674512144379207122956) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 98964502642699) (lf 6272640667264605274138) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 16643981340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1116994970625966138) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 1130534358286712852) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 7084387492795500675124) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364932) (lf 8265123239698251857992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 1130514568150859812) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 8486367048604578218008) (lf 10805780629) (lf 10805780629)) (node (lf 8523358267) (lf 7822257256844736544822) (lf 8523358267) (lf 8523358267)) (node (lf 53332690001999) (lf 14228111444) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 1103509466014089296) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 981884780365135900) (lf 12013854883) (lf 12013854883)) (node (lf 15503909059) (lf 12214681654) (lf 15503909059) (lf 15503909059)) (node (lf 1099005867796758692) (lf 1130493675550572552) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309935) (lf 792710506137124876) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 738678309751390228) (lf 155659)) (node (lf 125905692565637) (lf 963875879145439260) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 9150485882748046737466) (lf 13490495625) (lf 13490495625)) (node (lf 57731273498697) (lf 1103463281961631756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835717) (lf 102263910383674) (lf 130852622024792) (lf 112711552835717)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 1130534358420930582) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190661) (lf 8264916047727113371672) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 8265042163909842763828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 8265096220299510841420) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 1103503965637296166) (lf 3211535) (lf 3211535))) (node (node (lf 981886983751221386) (lf 8412670144302153367576) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 7527172402059630149686) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 123159932829786) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195205) (lf 720658412878348296) (lf 3195205) (lf 3195205)))) (node (node (node (lf 873787397950750852) (lf 117657073008668) (lf 7674755343157132083220) (lf 873787397950750852)) (node (lf 11879637157) (lf 1117004865827602460) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 9150539925943575281722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1103496267310956556) (lf 7449960523) (lf 7449960523))) (node (node (lf 1302667) (lf 13691347020) (lf 8191291225207982391364) (lf 1302667)) (node (lf 909359) (lf 9150539918246993887276) (lf 909359) (lf 909359)) (node (lf 1008921229322190992) (lf 9150611986836148224064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264484952) (lf 134701181567012) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 84023517546408279781031942) (lf 98966247473176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688375) (lf 116560312827956) (lf 16711688375) (lf 16711688375)) (node (lf 103971162662587912732344344) (lf 1035940071595622476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195163) (lf 1103489672657010736) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 8412724187497681911832) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943859833552900) (lf 8043735279319965663286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564843680) (lf 136354475212896) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227993) (lf 8560226073697495678984) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074117765) (lf 94567328989228) (lf 792716003695263766) (lf 11074117765)) (node (lf 1908873) (lf 119855223881756) (lf 1908873) (lf 1908873)) (node (lf 114912724082885) (lf 1008908579568877626) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538449985582) (lf 1130500273425743892) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11879456909) (lf 1117015862219309152) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 94566456573996) (lf 12953460911) (lf 12953460911)) (node (lf 8043744303020015894674) (lf 8412670170690432434248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007261) (lf 134705073881182) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 7822257240352062128152) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126003273486450842) (lf 1026919678201331764) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956382669815962) (lf 8412724220483030745172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 1103509465208782916) (lf 3260711) (lf 3260711))) (node (node (lf 8265006124671624741008) (lf 819754091852234780) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167502018) (lf 8412724203990356328502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 16644030584) (lf 7047258149) (lf 7047258149)) (node (lf 3391845) (lf 8781316788803793485836) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13490135177) (lf 918834388870463542) (lf 909811793030365210) (lf 13490135177)) (node (lf 837765199679471754) (lf 8043591158634331406380) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 8265042170506912530496) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1103472078725873686) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 810731499300290584) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 8264979113515059462196) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 8412724213885960978504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 1103503965503078436) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 7527172385566955733016) (lf 1269787) (lf 1269787)) (node (lf 8523358255) (lf 8412553067204515938358) (lf 8523358255) (lf 8523358255)) (node (lf 69825364451415) (lf 9150566962934502342742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 138003608223832) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 12214255644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200129730) (lf 12214845494) (lf 126458200129730) (lf 126458200129730)) (node (lf 108203214782563847118798886) (lf 1130496974085505032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391859) (lf 936825694213242892) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 774702708119928856) (lf 936836693356052500) (lf 548899)) (node (lf 10847144907794593103878) (lf 1035933474257109020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035269) (lf 8043699252721969889338) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598311496) (lf 134700912967692) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 918828891648401546) (lf 1116994970222804999) (lf 1044925280483475492) (lf 918828891648401546)) (node (lf 846771849111306380) (lf 109962706092076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292496) (lf 963875881829974080) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 1130494776270176282) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 774702707247513624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 900818889976905780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106505241) (lf 8265105227498765598796) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 1130534359494672422) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514260) (lf 954846692342661144) (lf 156132597514260) (lf 156132597514260)) (node (lf 1728707) (lf 8412616117599299239990) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 126458467762266) (lf 1843297) (lf 1843297)) (node (lf 3293515) (lf 87970057748488) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 9329000476) (lf 1044916484390453268) (lf 2483101701)) (node (lf 11879637129) (lf 1008922871206674460) (lf 11879637129) (lf 11879637129)) (node (lf 927853687049044106) (lf 963872581952913466) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 1103509461450686476) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 14227767307) (lf 936859779073704010) (lf 1695903)) (node (lf 11745452199) (lf 117659287601196) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1116998268758081600) (lf 5839167571) (lf 5839167571)) (node (lf 17249018103) (lf 134701584220202) (lf 17249018103) (lf 17249018103))) (node (node (lf 118209782161559) (lf 7084369463003828371480) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581237) (lf 8412679166894570913844) (lf 1581237) (lf 1581237)) (node (lf 1558297154224275530) (lf 1117004865827848268) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 1130517867491098672) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 1008889887871205400) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 9150539923744552026166) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 15301689444) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 5682263784414951669772) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 819754097556504628) (lf 1044917583902081046) (lf 13221798021)) (node (lf 58827831877675) (lf 15033171996) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1026922978078392378) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1103496267847827476) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 15436177510) (lf 14026940553) (lf 14026940553)) (node (lf 12953460881) (lf 7084369478396991160372) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522516036) (lf 954873080621727816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523735135) (lf 138004682506350) (lf 8523735135) (lf 8523735135))) (node (node (lf 1261056275853246472) (lf 837753100688637976) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559227) (lf 12080463924) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 1026937270387376212) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 134703731114058) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 981883680853491740) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1008906380545622070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425541) (lf 1130484879457419272) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309929) (lf 6272586616372495335436) (lf 3309929) (lf 3309929)))) (node (node (node (lf 352267) (lf 12214255627) (lf 936838893184614436) (lf 352267)) (node (lf 24741897609229) (lf 8043600165833586163756) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712335) (lf 8265060184905422045248) (lf 1712335) (lf 1712335)) (node (lf 2023635) (lf 1130496975025029142) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 954846689523630104) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 7379562419573154644020) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1008916276150272072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 1130534359360454692) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 8412616101106624823320) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417493144888000542) (lf 9150422830154240180278) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 105784551419033653416149022) (lf 123159664394326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 1103509466953613406) (lf 3359035) (lf 3359035))) (node (node (lf 10773132750418740527108) (lf 900822184887795740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 7822284280641524072506) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 1103492968507588616) (lf 16040927463) (lf 16040927463)) (node (lf 3375481) (lf 1071933684510818316) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 954846693215076376) (lf 6272631656766815633428) (lf 1335429)) (node (lf 12282290339) (lf 963880277192015900) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 918836585679126586) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1103473177566429196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 102263037575179) (lf 1044926379995103270) (lf 647185)) (node (lf 3288719399) (lf 918828889097732140) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 981890280339488832) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 1130511268944838682) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087049461892) (lf 7379508360984463310872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577388711) (lf 918833287144243252) (lf 16577388711) (lf 16577388711)) (node (lf 53332287332377) (lf 8412724216084984234060) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 1130514568553513002) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 900819989488533558) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 136354072559706) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342673) (lf 8781442887394336833544) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 810742500255236140) (lf 693636811892932630) (lf 2483200005)) (node (lf 1450149) (lf 116556688949276) (lf 1450149) (lf 1450149)) (node (lf 44535388921925) (lf 8412697184591615311930) (lf 44535388921925) (lf 44535388921925)) (node (lf 876589) (lf 1130488178797658132) (lf 876589) (lf 876589))) (node (node (lf 1140957193) (lf 1117010364661170262) (lf 8781650089261079969866) (lf 1140957193)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1116998269160849472) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 134703329050692) (lf 2056411) (lf 2056411))) (node (node (lf 819742003801809042) (lf 8412535036313332006936) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2040001) (lf 119858847760436) (lf 2040001) (lf 2040001)) (node (lf 12765570287405265141786) (lf 1117004866230616140) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 1103509463866605616) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454623) (lf 126454038577176) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 963870382929657910) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 15301853284) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 98965375500340) (lf 792721505682587674) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 125352782102556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 1116994970223198266) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 1130525562193559572) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 8456585227) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 819754095341912116) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 963880278534307912) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17248821441) (lf 1130496975964553252) (lf 17248821441) (lf 17248821441))) (node (node (lf 88520954929289) (lf 7379562404179991855128) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058221) (lf 1116991672091082804) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 126458065109076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 1130531063375659082) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 1116991671687872540) (lf 11476967587) (lf 11476967587)) (node (lf 14430101705) (lf 1026920779055136822) (lf 14430101705) (lf 14430101705)) (node (lf 1099005867797004484) (lf 1130488177992351752) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162479) (lf 936836692819181580) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1400971) (lf 900822189384204346) (lf 93469226500138) (lf 1400971)) (node (lf 3020201997) (lf 9150404810258172526636) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 112163071557696) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1130514567211335702) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 1035911484024258584) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716439) (lf 126457259802696) (lf 16577716439) (lf 16577716439)) (node (lf 3293449) (lf 1130500274633703462) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 900803496814116888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 21475369008) (lf 7896071254737473241142) (lf 21475369008) (lf 21475369008)) (node (lf 105785658223678075989245982) (lf 1026938371241181270) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277119) (lf 1103512766159634536) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 1008908577555300380) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 8412580091001303466042) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911075) (lf 134699301928968) (lf 16040911075) (lf 16040911075)) (node (lf 3473785) (lf 7453160227091591118868) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 6272586620770541846548) (lf 286725)) (node (lf 15369281669) (lf 900825483422728220) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 8043681238323460374586) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 1130531058946473992) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 1008908580441292858) (lf 1044949473497514064) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 837764097147093036) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1130525562327777302) (lf 2040053) (lf 2040053))) (node (node (lf 99516071190675) (lf 7084324427007554584600) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170901) (lf 7527172400960118521908) (lf 12148170901) (lf 12148170901)) (node (lf 48934106603593) (lf 13422805064) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 1130517866820010022) (lf 3293453) (lf 3293453))) (node (node (lf 837756402512576650) (lf 7896161310237346398232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 14362329174) (lf 122610245099679) (lf 122610245099679)) (node (lf 3506497) (lf 720657313366704136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 100064886702108) (lf 765693306419363860) (lf 1335443)) (node (lf 127005875298467) (lf 981896874993221660) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 8265096210403906191418) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638241481) (lf 1130500272888872972) (lf 15638241481) (lf 15638241481))) (node (node (lf 1302673) (lf 105562445430848) (lf 936845485422542896) (lf 1302673)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1008911878103760960) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577650871) (lf 1103509462390210586) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 8264952076524132401176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711606453) (lf 8265096207105371308084) (lf 16711606453) (lf 16711606453)) (node (lf 53332287234073) (lf 125358016593996) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490073) (lf 1103509463463952426) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 918834386655871030) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 1026943868799320160) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3539285) (lf 909801897425715208) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 981879286095626284) (lf 738672808166719510) (lf 11074084997)) (node (lf 1450121) (lf 1008926169741606940) (lf 1450121) (lf 1450121)) (node (lf 5167996941) (lf 1008908578226700346) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324327) (lf 1103475377126588436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 119855223881735) (lf 1044957166320730200) (lf 5436219409)) (node (lf 1369129474381414416) (lf 126455380754476) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14430134419) (lf 9150503904843137646664) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 138002669240400) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 7084387477402337886232) (lf 1253401) (lf 1253401)) (node (lf 3959775259) (lf 9150593965840568942644) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029675162) (lf 8265123246295321624660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 1130514570298343492) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837821472912) (lf 10201579544) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289221) (lf 981884781439172662) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 16643981418) (lf 57731139264581) (lf 57731139264581)) (node (lf 3490145) (lf 666609716570521612) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205138888510980100) (lf 98965375664180) (lf 6494019610548032061466) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 1032220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 7527172407557188288576) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1130488178931875862) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1032203) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 7527109350565335220276) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 119860189937736) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 1103496268921569316) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 105563317338136) (lf 10268876937) (lf 10268876937)) (node (lf 4362526767) (lf 7896044233139708969014) (lf 4362526767) (lf 4362526767)) (node (lf 69825498701911) (lf 1117009264277127252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326257) (lf 1103512764549021776) (lf 3326257) (lf 3326257))) (node (node (lf 15235080355) (lf 1026920777309929500) (lf 15235080355) (lf 15235080355)) (node (lf 15503909071) (lf 1116992771199942710) (lf 15503909071) (lf 15503909071)) (node (lf 1892455) (lf 1103473177297993736) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 7674755338759085572108) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 747685509006147604) (lf 286731)) (node (lf 8412526040113556504708) (lf 981890277923356700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 900822188511789114) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 1130484879725854732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 774698310208405636) (lf 12482723847) (lf 1044957170078908510) (lf 774698310208405636)) (node (lf 846773498580123812) (lf 9150449846254446313516) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750363153) (lf 8412679173491640680512) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 134700913082394) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 8412490000317058220056) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8412616116499787612212) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 116561923440716) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 1130525563401519142) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 954846691000483864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 7822320307239519846454) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 9150593986731289870426) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 675614716802023432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 123154631229468) (lf 909808494495481876) (lf 1089541)) (node (lf 1368229) (lf 112158642372636) (lf 1368229) (lf 1368229)) (node (lf 120410416455883) (lf 954865384040333370) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 1130517865075179532) (lf 7449960491) (lf 7449960491))) (node (node (lf 1433739) (lf 112159515197516) (lf 8560226106682844512324) (lf 1433739)) (node (lf 11879702699) (lf 954857687458938924) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1026926276613275712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161192) (lf 137999716450340) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615582834835) (lf 9150395792063801491480) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499289) (lf 9150539922645040398388) (lf 1499289) (lf 1499289)) (node (lf 103972048137830297449857048) (lf 126457528238156) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244315) (lf 1130511270421233712) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 1008889886529028120) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 8265096208204882935862) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214430625952) (lf 15033417824) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3277145) (lf 999873890375893000) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 909809594007109654) (lf 13221601413)) (node (lf 1044931881714614408) (lf 1026943867054456860) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082829) (lf 1026922976736215098) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 1103489670777962516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026940557) (lf 15301640203) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 136350985551916) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 954873079279550536) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 138003608764510) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 8043618169236979400728) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126003273486385306) (lf 125356405981236) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101305051) (lf 1008922871877861460) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 1103512763743715396) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453030032) (lf 837768490630152220) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7822338331541218279556) (lf 1008906379203444790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 1103458883646619656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359079) (lf 675616915825278988) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900803498022609028) (lf 981884783653765174) (lf 936833390794637338) (lf 900803498022609028)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 900825485704495168) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1130493676490096662) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 837753097467166744) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1008916274808094792) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 1130525563267301412) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 7822320290746845429784) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358239) (lf 8486340043499488362550) (lf 8523358239) (lf 8523358239)) (node (lf 69825364451407) (lf 981902374967394390) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 134705744511064) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 1116992771199516700) (lf 1351717) (lf 1351717)) (node (lf 126458200178888) (lf 1116992771602710582) (lf 126458200178888) (lf 126458200178888)) (node (lf 13208400238713586335782) (lf 1103478674856214536) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3424627) (lf 8781587004781436207116) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731505138958360) (lf 87970863054868) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 12885426204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 8265060181606887161914) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835916005) (lf 137999447851020) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828891447050372) (lf 1116994970222805003) (lf 765703202024013862) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 8043699245025388494892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502259728) (lf 8412697187890150195264) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 1130496975293464602) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 6715425574329711493144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388647) (lf 8043699249423435006004) (lf 12282388647) (lf 12282388647)) (node (lf 66526426882073) (lf 117661435084876) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 1103478677137915946) (lf 3162391) (lf 3162391))) (node (node (lf 156132597514252) (lf 8265105198911463276568) (lf 156132597514252) (lf 156132597514252)) (node (lf 1859779) (lf 900819988146356278) (lf 1859779) (lf 1859779)) (node (lf 53332690018385) (lf 1035947769519194202) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342667) (lf 1044923083607834632) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 229387) (lf 1071938082557329428) (lf 4630585349)) (node (lf 15637815463) (lf 1026937269984591900) (lf 15637815463) (lf 15637815463)) (node (lf 981897982156300426) (lf 117660227125306) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164155175485482) (lf 1103512759985618956) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 1117009265149542484) (lf 999910174259609674) (lf 1695919)) (node (lf 16040452267) (lf 119858310889516) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 105561572851776) (lf 6107603027) (lf 6107603027)) (node (lf 16712130793) (lf 138000119103530) (lf 16712130793) (lf 16712130793))) (node (node (lf 118208171532435) (lf 7379517368183718068248) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482905) (lf 117659824472116) (lf 1482905) (lf 1482905)) (node (lf 1558297154224275482) (lf 112158642618444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 134701986283568) (lf 3391773) (lf 3391773))) (node (node (lf 999887088878043286) (lf 1026904285038542872) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377182403) (lf 954863185017077814) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1117018059967381604) (lf 7181492323) (lf 7181492323)) (node (lf 3490139) (lf 720657313635139596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 837768496066019380) (lf 1071939182068957206) (lf 73735)) (node (lf 90067113590792198824411146) (lf 123153758814236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 126456320278586) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040706222) (lf 1130517865612050452) (lf 16040706222) (lf 16040706222))) (node (node (lf 11879587985) (lf 868363) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 7822239241346715402292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522515988) (lf 8043744296414825070664) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640414) (lf 1103473179177041956) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954929301) (lf 102264782405656) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107381) (lf 98964503085108) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 125358553464916) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 138002265997386) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 1008905279020367900) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1026920777712959542) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425509) (lf 1103464381204840456) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342697) (lf 6493947545257412608012) (lf 3342697) (lf 3342697)))) (node (node (node (lf 614411) (lf 1116992772475125814) (lf 90170691616804) (lf 614411)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 8412634137495366893632) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1103478675795738646) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 963853888912588824) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 7527136372163099492404) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 8486529204579442917448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211529) (lf 1103475378334548006) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 900803495471939608) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719620319854622) (lf 837769594705231926) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 105785658228184424664186910) (lf 9150593984532266614870) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3522875) (lf 1130531064717836382) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923200854310916) (lf 918836583665713180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 7896071256936496496698) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 1130514566271811592) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408249) (lf 5682272796012252938260) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 981868290979348504) (lf 738671708655091732) (lf 1597573)) (node (lf 15503515811) (lf 1008916274136809500) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 112162668904506) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712016103) (lf 1130494775330652172) (lf 16712016103) (lf 16712016103))) (node (node (lf 647199) (lf 102263910547514) (lf 909820589123387434) (lf 647199)) (node (lf 401455) (lf 112161729380396) (lf 401455) (lf 401455)) (node (lf 123709085573321) (lf 8412724209487914467392) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130775) (lf 1130514567479771162) (lf 16712130775) (lf 16712130775))) (node (node (lf 954862087250813060) (lf 7527082313574408159256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577388695) (lf 112162266251316) (lf 16577388695) (lf 16577388695)) (node (lf 66526426865737) (lf 1008918473831350348) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 1130517867088445482) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 9150548914451132366872) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 8043699250522946633782) (lf 46734143692867) (lf 46734143692867)) (node (lf 193520556769360) (lf 14630764634) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375445) (lf 7674728314962298044424) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 819749699509993516) (lf 8191048005539336503318) (lf 4630683653)) (node (lf 11879620745) (lf 1008923970718318620) (lf 11879620745) (lf 11879620745)) (node (lf 5436448843) (lf 981886980462428218) (lf 5436448843) (lf 5436448843)) (node (lf 827469) (lf 134700913033236) (lf 827469) (lf 827469))) (node (node (lf 3288473613) (lf 1026940571136852058) (lf 999913472794493008) (lf 3288473613)) (node (lf 35737416605713) (lf 1026915280154820652) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 7896125307828606435400) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 138001863934020) (lf 2056379) (lf 2056379))) (node (node (lf 963857191877664914) (lf 8486322012608304431128) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2039961) (lf 981883683269722164) (lf 2039961) (lf 2039961)) (node (lf 122610245066955) (lf 8265105231896812109908) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178789) (lf 1130531061630828592) (lf 3178789) (lf 3178789))) (node (node (lf 123705863905425) (lf 10201415704) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377215173) (lf 117659958689846) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 1117018060370149476) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 6493920523659648335884) (lf 3342687) (lf 3342687)))) (node (node (node (lf 40133852209157) (lf 12080021511) (lf 87971265708058) (lf 40133852209157)) (node (lf 96218878664867) (lf 15435874332) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989769868) (lf 102263037968442) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974899) (lf 1103509461987557396) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 9329164394) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 100067638165556) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 117661166649416) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303889002688) (lf 1103478676735262756) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805780631) (lf 7822284261949826400280) (lf 10805780631) (lf 10805780631)) (node (lf 4362559543) (lf 7084387493895012302902) (lf 4362559543) (lf 4362559543)) (node (lf 53332690034767) (lf 14227947604) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 1130534361910591562) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 98964502642716) (lf 12013838499) (lf 12013838499)) (node (lf 15503843529) (lf 1035927976967716918) (lf 15503843529) (lf 15503843529)) (node (lf 1099005867797004452) (lf 134700912934920) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244399) (lf 87970326183948) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1663115) (lf 918836587893719098) (lf 96767761383472) (lf 1663115)) (node (lf 97318390292645) (lf 7379535393577343860780) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 9150503900445091135552) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1103496267982045206) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 83569997479960) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856932) (lf 864790091615698996) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038103) (lf 13422641224) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 1103489671985922086) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 7896125281440327368728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559201) (lf 8043645207327418089526) (lf 12953559201) (lf 12953559201)) (node (lf 123710025195735) (lf 126458199326806) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309887) (lf 1130534363923857512) (lf 3309887) (lf 3309887))) (node (node (lf 12148121765) (lf 1026922976333217820) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 864793390150582330) (lf 57729259970569) (lf 57729259970569)) (node (lf 15504007335) (lf 137997836812296) (lf 15504007335) (lf 15504007335)) (node (lf 3506553) (lf 675621313871790100) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 6493947549655459119124) (lf 548869)) (node (lf 99517413499013) (lf 918839882200645660) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 8265042167208377647162) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 1103512759717183496) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 1026922978950807610) (lf 122056528871512) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 9150539929242110165056) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 1103509462121775126) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 7822320306140008218676) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 7896161338824648720460) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 134701315194918) (lf 3326221) (lf 3326221))) (node (node (lf 981871590588432522) (lf 8043735262827291246616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 9150449851752004452406) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 1117010363788755030) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522881) (lf 666607517547266056) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 102263909990428) (lf 792714904183635988) (lf 1597587)) (node (lf 127005875364007) (lf 1008918473160097820) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 8412670162993851039802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016073) (lf 1103489670241091596) (lf 16712016073) (lf 16712016073))) (node (node (lf 1433745) (lf 13422911560) (lf 999895880608448560) (lf 1433745)) (node (lf 385063) (lf 8412670155297269645356) (lf 385063) (lf 385063)) (node (lf 1008921229322191048) (lf 1026926275271098432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1117028512710705334) (lf 1130531060154433562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546404981246148614) (lf 8412526029114077249560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581239) (lf 8412670159695316156468) (lf 1581239) (lf 1581239)) (node (lf 66526963769369) (lf 9150611993433217990732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 1130531061228175402) (lf 3522841) (lf 3522841))) (node (node (lf 778271) (lf 9150566928849641881624) (lf 778271) (lf 778271)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714698912) (lf 126458870415456) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359063) (lf 936823495189987336) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 1008900883859898412) (lf 747680007421476886) (lf 13221568645)) (node (lf 1908913) (lf 1026940568519524380) (lf 1908913) (lf 1908913)) (node (lf 44535388872717) (lf 123157785346106) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 1130496974890811412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 119856096591962) (lf 1071978764487606360) (lf 9731940489)) (node (lf 11879702701) (lf 11543593004) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 7896161336625625464904) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 16442982488) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 7379535382582227583000) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414162721943142426) (lf 1008905281033994292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029609626) (lf 119860995244116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 1103496271069052996) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079192) (lf 1116976278928293912) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840311429) (lf 119858981978166) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264549) (lf 1032298) (lf 57731139264549) (lf 57731139264549)) (node (lf 3514795) (lf 8191020978444014092300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 837769595577647158) (lf 765696604954247194) (lf 9740205143286557491204)) (node (lf 837765199746654346) (lf 136347898544156) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 7822320312737077985344) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 134700913049622) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 1138814) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 7822257255745224917044) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 9150566955237920948296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 1130517866685792292) (lf 3260675) (lf 3260675))) (node (node (lf 10805780617) (lf 9150449835259330035736) (lf 10805780617) (lf 10805780617)) (node (lf 4362526751) (lf 8043618185729653817398) (lf 4362526751) (lf 4362526751)) (node (lf 69825498701903) (lf 8412697199984778100822) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 1130534362313244752) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 1035927976698888220) (lf 12013887651) (lf 12013887651)) (node (lf 117661570236610) (lf 100064014712886) (lf 117661570236610) (lf 117661570236610)) (node (lf 61029942616103) (lf 1130494775062216712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3482023) (lf 909804096448970764) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 765699907515662356) (lf 286739)) (node (lf 1368103) (lf 1008911876090232860) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 7822338323837052616762) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 1130485979237498892) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918813498284261508) (lf 12482723851) (lf 909817290588504100) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 7527172396562072010796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 963875880487796800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 137999447965722) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 109963242962996) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 9150539935839179931724) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 1103509463195516966) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 116558433779736) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 125358956118106) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 693629115311538184) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 126450682527751) (lf 936830092259754004) (lf 872488965)) (node (lf 15637733541) (lf 963886874261880860) (lf 15637733541) (lf 15637733541)) (node (lf 120410282221763) (lf 8043744288718243676218) (lf 120410282221763) (lf 120410282221763)) (node (lf 7181459499) (lf 134699570364428) (lf 7181459499) (lf 7181459499))) (node (node (lf 1695883) (lf 963886877818667092) (lf 999906875724726340) (lf 1695883)) (node (lf 11879702695) (lf 8265105209906579554348) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 126456722931776) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 206716307161176) (lf 134701315784742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118207768879251) (lf 810731504266543128) (lf 118207768879251) (lf 118207768879251)) (node (lf 2039991) (lf 954862085505450036) (lf 2039991) (lf 2039991)) (node (lf 1794139) (lf 1035940072937799756) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 1130514568956166192) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 954863183674900534) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 1117015861346893920) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 1044909887320686600) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 936831191771381782) (lf 11074183301)) (node (lf 1400875) (lf 1035951066443415580) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 125356808634426) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902862) (lf 1103492969312894996) (lf 16040902862) (lf 16040902862))) (node (node (lf 10805715081) (lf 15301959780) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 11543756844) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 116561655005256) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 134705744969832) (lf 1810621) (lf 1810621))) (node (node (lf 1261056275853262868) (lf 8264979098121896673304) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224218816401005428890) (lf 1026919679543509044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853205) (lf 123159530176596) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 1130534361507938372) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 864790088797028380) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1130480481410842632) (lf 6778560549) (lf 6778560549)) (node (lf 3457383) (lf 720660612170072076) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 100062672109579) (lf 999883785980543002) (lf 106507)) (node (lf 26941055131685) (lf 810742498040643628) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 109964048269376) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1103473178237517846) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 864774695634042904) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 9150422829054728552500) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 123158724870216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 1103509463061299236) (lf 3514795) (lf 3514795))) (node (node (lf 50029859676187) (lf 7896107267041817853976) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523309111) (lf 837769593363054646) (lf 8523309111) (lf 8523309111)) (node (lf 69825364451359) (lf 8412724221582542372950) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 134706147213400) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 100064014286876) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178882) (lf 7379562422871689527354) (lf 126458200178882) (lf 126458200178882)) (node (lf 15638257891) (lf 1130500272620437512) (lf 15638257891) (lf 15638257891)) (node (lf 3506547) (lf 999876089399148556) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 819738704393715736) (lf 1044923084413141012) (lf 1138821)) (node (lf 10847144912193109417990) (lf 1116998268757737500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595131529) (lf 8412634134196832010298) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608659657) (lf 1103472078054785036) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253969) (lf 1116994971498381370) (lf 909818390100131878) (lf 253969)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 119859653066816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 1130500273828397082) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087250813074) (lf 6862999526919656341528) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388631) (lf 8265060178308352278580) (lf 12282388631) (lf 12282388631)) (node (lf 53332287332425) (lf 119860458373196) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 1130500274902138922) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 8412679151501408124952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 109963377180726) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 14630600794) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178833) (lf 738665111585325064) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 8455946247) (lf 720660612841160726) (lf 2483134469)) (node (lf 1368201) (lf 116555346771996) (lf 1368201) (lf 1368201)) (node (lf 981897982089117834) (lf 963872583295090746) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 876645) (lf 1130534357749841932) (lf 876645) (lf 876645))) (node (node (lf 927837191354318986) (lf 1008923973604081750) (lf 1044946171204403274) (lf 927837191354318986)) (node (lf 16040452263) (lf 1008900881645305900) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 136352327729216) (lf 6107619411) (lf 6107619411)) (node (lf 17249018089) (lf 134701986873392) (lf 17249018089) (lf 17249018089))) (node (node (lf 118209782145171) (lf 7527091320773662916632) (lf 118209782145171) (lf 118209782145171)) (node (lf 2039989) (lf 9150548929844295155764) (lf 2039989) (lf 2039989)) (node (lf 1558297154224209946) (lf 136353133035596) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 138000521166896) (lf 3440925) (lf 3440925))) (node (node (lf 106113677910169) (lf 125354526933016) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 8412679167994082541622) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 125352782151780) (lf 15504023779) (lf 15504023779)) (node (lf 3539291) (lf 6051198665889813790732) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 738678310154043418) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1035953265466703900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 1035930177333149754) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 134700107235348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027071633) (lf 1138794) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8043600170231632674868) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 8265105225299742343240) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249018081) (lf 1130494776941264932) (lf 17249018081) (lf 17249018081))) (node (node (lf 84122774184073) (lf 9150422813661565763608) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107373) (lf 136351522422836) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 9150611997831264501844) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 1130525565817438282) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 1026919677798285340) (lf 3422871587) (lf 3422871587)) (node (lf 14430052547) (lf 125356540198966) (lf 14430052547) (lf 14430052547)) (node (lf 125909316706469) (lf 1130485978969063432) (lf 125909316706469) (lf 125909316706469)) (node (lf 3441003) (lf 693631314334793740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155211) (lf 100064887291958) (lf 936839992696242214) (lf 1155211)) (node (lf 3288703013) (lf 819749697295401004) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 8486421113790339317824) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1130500273559961622) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 1008889885857382424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 7822284277342989189172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967038163) (lf 125357748158536) (lf 14967038163) (lf 14967038163)) (node (lf 3227913) (lf 1130496976098770982) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 109961363914776) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696716321784971294) (lf 7527136373262611120182) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 105785658228184424664121374) (lf 1026938369899003990) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211583) (lf 1103512765488545886) (lf 3211583) (lf 3211583))) (node (node (lf 11611185315) (lf 954865381221548060) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 8043645209526441345082) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1103496267042521096) (lf 16577798375) (lf 16577798375)) (node (lf 3424633) (lf 720658413683654676) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 10200743947) (lf 6272640663966070390804) (lf 1204363)) (node (lf 12282355879) (lf 1026930672914726940) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 9150503897146556252218) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257865) (lf 1103475376589717516) (lf 15638257865) (lf 15638257865))) (node (node (lf 647215) (lf 105560230330379) (lf 999892582073565226) (lf 647215)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 1008911876761583680) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 1130517866014703642) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 7822230218754297856024) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 918833288486420532) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48933972287513) (lf 123158993305676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326231) (lf 134701583630378) (lf 3326231) (lf 3326231))) (node (node (lf 253979) (lf 963853891597418520) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212065) (lf 1117012562812010586) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391829) (lf 882780299661443080) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 837764092583575559) (lf 765699907649880086) (lf 4630814725)) (node (lf 15637815461) (lf 1026938369496236060) (lf 15637815461) (lf 15637815461)) (node (lf 44535388921869) (lf 119859250413626) (lf 44535388921869) (lf 44535388921869)) (node (lf 827437) (lf 137999447916564) (lf 827437) (lf 827437))) (node (node (lf 5435957261) (lf 119856096428122) (lf 1044949469739286608) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 125355869110316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 8265060189303468556360) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 134703731703882) (lf 2105595) (lf 2105595))) (node (node (lf 963870386017198226) (lf 819738702179123224) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1116998272919437464) (lf 8412724202890844700724) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245066907) (lf 8412679184486756958292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 1103512762401538096) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454617) (lf 1116976278525526040) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853765) (lf 963870384271835190) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 15435907174) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 7231790286609372577804) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852274697) (lf 12080021515) (lf 6272631660065350516762) (lf 40133852274697)) (node (lf 102816082665643) (lf 126452293746716) (lf 102816082665643) (lf 102816082665643)) (node (lf 990904631520952460) (lf 136351925076026) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 1130531059751780372) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 9150404814656219037748) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 9150548940839411433544) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 1130500274499485732) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 8043645190834743672856) (lf 10268893321) (lf 10268893321)) (node (lf 4362559535) (lf 7379535399074901999670) (lf 4362559535) (lf 4362559535)) (node (lf 69825498701915) (lf 116556689129556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 134704133767248) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 837769590141796380) (lf 15235063971) (lf 15235063971)) (node (lf 15503909065) (lf 126456051843126) (lf 15503909065) (lf 15503909065)) (node (lf 9003056068993060733092) (lf 137999447818248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260783) (lf 747674509863337996) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1155085) (lf 954865384912748602) (lf 107762877661252) (lf 1155085)) (node (lf 103915728511147) (lf 7527109346167288709164) (lf 103915728511147) (lf 103915728511147)) (node (lf 1827023) (lf 8043735284817523802176) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 1130517865746268182) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 10200776728) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347856916) (lf 105565196386356) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577650839) (lf 1117002666804592712) (lf 16577650839) (lf 16577650839)) (node (lf 3178765) (lf 1103492970520854566) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 8412634115505134338072) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953460897) (lf 8265006136212335362102) (lf 12953460897) (lf 12953460897)) (node (lf 123710025162959) (lf 14362165334) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935))) (node (node (lf 11611185285) (lf 12482723868) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 105565599039546) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1103503963624030216) (lf 16577847527) (lf 16577847527)) (node (lf 3539321) (lf 8781325800401094754324) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p35415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5474b81ef1b6e091c2ee434386862b6e1b78dc6868745ec03c83430d861aec33d866f0d7e1af4923836315b608b411d831f170606261c181a903112b6e56d832306662e0a56dd17b248e1b0c33386770d7e492456d8b8306760ce45f2893f0d1e492c0f78bd50bba091c9218382a4971b0433386791cda0bf43b787890ffe1abc290814b0a522ebc6f18b950816138a924c6670cf619dc337831f064e08e42ee863f194d491e333867b0cee19bc5f3831f045a08e42ee863f1b6d491612282411d2e09bc7485243835246028bdc1af22f5490603c86bb0d7a039c0c551d188d6474291fc32706662b6a91ec0c922e548ee23b8654a4733a543198e9ca1ef43dc6ed456f88c611f423b84830ade45e40628f611ea214c474f456f82ee15bc75152378902195291ac477016d48ce2f28650a46311ac902522f9c7e3a3c0c78e14a45b02cc32a5223819e070a8cfc0a1233e1d4a70cd2231c323882915c6bb22663c6a914c7f10e91391e7398e471bd6489e0a38122a44b030405e8dcea44709d41388eda8def1fc437b520780b2481a910c6331e01487e35d846d2409487602b80a1237e04aa90dc0a10e121b86370875b0585486606280a0a42f20243b95215881601b2909c14b1ea948468998e7a8dcb1d2437287dd0c91483e35d9132a41b0bf4905d15f0d59482619681c2a38f1d4c8e382c09c3309bc70c416180860582903c03100c145868b086aca40b44cc780470190061c02901c30d22f9474635d91d0a4031aec0628eb121da3c128ffd1db1ec147f68ed8e30a3f701cc02c81d523c647e612b874723ef200c3a951f1808246428ded1bd0e913b5e76b804b23e147d602c91e2a3e701dc8f8c0cd011947be38488010dfd47b605e8275058147ae03b80410119462e238918a8ddb02843768712a3d31c3405051e78dd60b028f2c1cf04d5478e0ea8212a3c3179c2088f3ca31701dc35d918aa3bf009413551dda2663cba8bdc07922f5476e23f86bb09fa16428ecd1811d3d475e05087090dc21d6c16051d58d7611b48e9d1331d8147468998e9ca39f01840018122a39b03142349178a397020c15f91c98e02471e401875ca38b01f423880b6a3871fc438c51c1997232c43228caea37f1c648dec7f10e191bae3758762a37718cc73d51b980e201cc74a51b7818a03046fc517380ee45ca38ac8010e2945de03080a122ee1bca8dac379058546ce3f0872ea36314c476651af8d7a078413551ad880e0f3a8c9d1930e89460e35d917522f23d9c8b89182a357067409151a990021d128d3c8030e55469614a91a383b609aa8d0c0a10e56467e401870aa33b012c046519b81ca04ea8ccc71b0fc21d2a8cbc12300c2465638a919390021bca8c8c40f00d9463e21c8426a31b11cc05b518b889a10d28c4ced321da3d9a88ac07d2229461e375874ca2df1aec8b751858e9a02843758710a2f71af435d917aa30743b47bc51818d7a1aec8bfc079031145f60ea8210a2f703b40c65179857e02843ad917790021c228bac6bb018a0afc3ad86e10e120284232916ea2e7012404651718d7611ac8b7d1331eb91f3603c818c8de31fcc37887cd0bd145b633c866f07d20fac23f850083cb1a241db855709c5078e0f181e50d0545ae342861b0d7145a626a915b8f461abc377c6ef0ff9201e8ad8806a2cf1a4430686aaa2cb05d40c951638f460b6c377876d05fd458617f915f8fea1da64028768a2bb1fd4357515b8de21fcc35751598cc20bfa8abc68f0d5d45560ef802aa2a7166425987c322a31e8426a514f896a14d23b8c8090ee145363cf88050f81452e16c82fe8fdb1fb433151498e6e1e863fc87a08e4b1bbc39247af90121eba3cec4f10f3a1e9e40487a6a28f1cdc3b5c7f90ed5451601280270b81450e09084f2a2830acc132513f8aae0f0c22c45978b2e12be3fb87f90f85129e25380a9095d44f634385daa27712cc269513989fa13dc07b5137860e03a40895135872243e2899c07d08f20e4421b513182aa0394089512f9a4a44b669b86091a5944ae1608745225320043ad434f8d7a0d5c1a751278d7a0d3a2c4c47f036613f42c4512586b21b42891c0a9016607120b0c0cf02c201b2890c7e10e35447e23c911d87d217de2f785f70d05446e057802a83bf07740ef8682a2331a8423c83e8a22f11e41f3511588f610da889c6b90d361a741f75111959a0d5c62f510f819e06ac0ad81c2a21b03ac265510b8aaa1172884c6710cfa1402883c465092544162af859a839b155423041c7839a02940e34a8d951a0d5c60051038b42440623a84aca1ff1af462e50fd90021e5a87dc2b10cad43e603e8479086143ce337850121e543de6fa85311c0143d634582030bc543ce35e8c328b3f06b40e181c50db6167c36850f18a021a8487750e980fa0e2c87450ef88e6101c2c5c38907d1161e2c580b30b0d439623990e4a1db06b42d084750b1943ae239840f07d11056069841500d943a622584710861439e239840f07cd439620784aca1c71a5429386ae84c7078413147cb900a1f2a870c6790cd6437e2aa86d0a1bb180486550db893a129405b50d99012201a86bc6930a2a1aba86ac0f5030d434e8698d4f0a0e35ca869c50d0a323502868c6950d5d433e25e84bf00554336866863b04062d4a866c201040629c2865c1e1056608a2864c4b70a65) (ReplayFast.packedGroup 6 0x9b421b8f010a62326c1bf8efb018245e293cc6551e2549c602a9270a4ef0d141b952758dee1d7a939c38907cd01a602a8068a4e300cc030526f8bca1962920cf2917ce3bca71fd2411c7d49ae935926da2663d5a935c0b3016211b49308f78a4cb18cc7ab5253a4ca494c0d48eb0a4d3015401a83fd00c548c635d9230a4cf0aac7945265a4ca06a435d91d2a4cb32d40b58189035249943198eb4a4cb06a405980b124c23b4a931c0b3016249863008658a3cb02c405586bd22fa08448e7d1e51d69465e02a91cf0f761d34108800f000a465a929c1a90362494c76651cf80aa1bec38e91cea2e311bc8b85253a4a645ec33d866f041e0c7c9308beaa37b46f410b5261835202cc05886d324bf1954769525d8d761af45e4836316cd496e050837524b31c3c92bc7e10ef5495675a8be71d59494e18881a924a345ec734524f8caa3a2a926d1cd1c1d484635d846b2421492e1888e76a493470c39652458e2209543acc7bb0eb1468e35e8edf1e2e01ec8d151fba3f63aa25f3c1db17cd47ee1a28f288f1b1fc43c651f9855a3bda8e6c0770d7a0a0413351af856219528ced1ef014144a638580a0a1fb028424a90fd0e1137261a28f16996b01ec4504cb391fa0dea5f3c6bd00f609f4134484b90963b225f2cbdf06de370a5c1c6f70e052d56071812295fb0d1412a4acb896e156c29a4a898ab6369253bc6c30d7a0a541498a37855a09aa450c6bd11411c163dd8704938301dc0658287233923f63a287828ddb1bb43cd48a183c20acc135489f913e03f40808a36913f263408188fc91131d6400a886f8f761ba2425ce690296377a3fbc4b50a4245a2377c6ef0f4512be25785988f631a3c356479f900a1ec23b9c40d09511d468e187548e8b1fe43fb43718e220282128c8050f3d087e16d82fe831309445f2837122f6212c36186bb0d7e1af43a2821f03121dca10fc84b0d8619ec337831f043e46bc1168327051a22223a2c84b0d8619ec3378379111215bc18f821f235e32ca2b7c3790d7a15ba1b8c6bd0e8a0dc41bc856f97062bf487f437184a21d144508be51d2e0a7436183711d2a46e46e4828d1d2609040ea8ddb04ae03043a89129057d0dc635f86c317ca1d143b9838306720ccc2b780b11d2e094436086670cf20acc15a8e931d5201643c9837116aa27045f383111cca04ec0728a891c750dc614e86bb06de0dc4369886f1d4647348768e9e8ee71af453b47458ade2f9474b829d04a20c3410f8e9300b20c9c191832d0e8a093c15a8e8f1d523a5c14e86bb0f261dcc65a83710da63a8c8768e9f113e47323b9c6c10cce19e41b18b5513820b6c1a3877310121d9c17f80f9151304042728d5e91131af45418acb06c62a223a2c0591d2a46e40ea91f922f915be5f282510d861afc8fd8e93111215bc1c183270e8947ee42586bd235e37248fd8a8315960d8c1938a88a3f71b0c6594dc98d8632cc4504a7797062ff2450c6bd14ee2a0a2b7c25117ca212c36186bf041e22241bc8383064e0cec19c856e90971b0c03d80770522212a3a2c6bb035606b40dd8e651d460c445f38bc50abe2f322b7c05917ca3a5c14e82510d7622846e48be710de2f14923874510021d6c15f80b9018a02dc74f856f21da3aa43698ea29b9322845f28e97053a094436186bd06de0c445658dc91cca04ec012826b1d2a0a348fd824304023a9c3048db691432f9474b829d04a21b0c35e8a8316de316c1888e65027600941358e95051a47ec12182011d4e182462648899d262f9474b829d04a21b0c35e92451d1e228487f8a83111622245fe836916de491c3a4832d0fe21d5412c8e9504d6076c14a88db8192070a450ce8f248a3a4c5f28e9704a22e0c19688a10172070a450cb83061a016414e88a106c60d8446e92470e9a1eec388924911b60282924c463016e195406b8ea908d23a7a923c0590d7a491a450c0590d7a228415f875f0fe21d24923d17d0422479474a5245a48a06ac74752459d2619ec33786bd1cca0c7c188923f97062dba659c22d05192f96128879317ca0d8c6e34a7795960dbc53b4b8397060d741b78cb497072f9c1b18b8297cb32c41668ac695fb0da45b7425184a21e4a56dd15f05f91e4e35e8c588dc3096c3aa87f10e92478c1a1c5e50c9d0b8e16d82fc84a32b6c3c9877310121fcc3b382e304a20d8c370425184a209b435e88dd248e45ec74a8343039e09a2370c6670cee1b84193832f064632d46598afd0d1e1ab417e860703da177492546e18cce19dc5f38b83247e0cec17e8be503da07bc34786ad17aa181c2ee42e384a20b8c370479384a20d1c17182e10dc30b6c1a1917b248e0d8c91f8afd06462e0a1a1c26d0d761af474a807b04d2099c00d802903b6078405380b5052e0ab415a84371d223a4c74b8ea91d3a09d402c821100ea11b4708874d01221eec21c87110f2610a41c38e9b08a63a7c06280a106e2371a128c251068649246e38363249a4914116823b1bb63a4c74b8055018245f43708744a49b3a441378e970cce19dc12385dd24962e0c5ea81ef247d492e193832315fa07bc6535249868609b436186670cee1afc186836f06ba237465a9249045a090c11d833306723a4c74b838316aa270418882711cca38440d5813b0192012c91e8025012238ec10681010bb60f0c6af52498cce19dc748833304de)) (q (ReplayFast.packedGroup 6 0x4a44949c0e3068a05f2948ce7b251f00442155265a50e06ec12c8cb51d6a3b4c35d86bd068a310c61e913321ff1b4c93247138e26028212cd253037632d48dc819b016602c402a86bb04b206b48dd928524d6028438588030e561d4c3c792872266473c1a2928d1eae1b4c31690fea51b0d1492ac63300224952945ce850a6239ea8e7cf790a6245ba12cc1bb016602c48dd825924c2473a931ce8b08da39ea8e9ccb524c2498a8ddccb524c2497212cc25923a606cc92981bb196a46e40cd80b30162015435d80a10e16200c395875322664984944928b02f2003c071825b23763a2a945c3452511096612c9287239f473c7695263a45611b47944259837632d4931925d24c605d492981bb196a46e40cd80a50156015435d80a10e16200c39587530f1e4a248998ed31d820044319842904b210e4040826d01263852944c1bb196a3ad28e9cecd0d7614c48e95263a4c606ea935c0b301621aec32a917124d54a1691585311e454a0e3698376a4ff028493cc70910021bcc0325267837632d4929925f831248e4754442b8c6610aa92ec2a324cd495612c86410851004615183450022004c0be842504b5473e23691cea49f1aec93651cf8d76475423791cea49b18ac91551cf835a49b28d1c709014146160028064837702cc05886550375270605880ab0d7a073c0ea9282837706ec425c2ab054e3c4a0ddc1bb03563b4c4e0884b24a61aec8c28f0d1d46468c7918345239e491e236926ca39f468c79181d524a63a8c038819b00aa1aec050870b10061d4c12d863324d9468e9298ea300e2066c05980b10156015435d86bd04d600a40e781db086e3bb47ab803308da491a8c2c9c1037606ac8d1924d249e46147589255035602c405586bd239d4956237819b00aa01c4050870d0fe21d2435f86c303560e0c108830d0da64954760853124f5496e13682c0a4ab01c423786bb19364a2c2988f2ea49f06ec0d592531d1d49360dd81ab24a6317474751a388de270492986bb23460624749924d226648e2926d253033602cc05880ab00aa1af413591cd0052073c708806f005e491e050920597821c242f288010de649e28d1c46f138206ec0d5819b016202ac02a86bd00e20284384870d0e1e20043f887e10de61d243dc8c5d230a3ac47608eb524aa1b4c298826b24e215ec01291e5028a13b4186813ea30b02cc05880ab0d761af420d8437005209ac9154c5d8d7a1b4c1a2862d18b91c1635d86bd0e09460e3198c3c938306ec0d5884b24a602c435d86bd018202ec0618e8f1d9a3b4c75c8e151d8a47348c58eb50e0b3b041a286330a6230f20ddc84b0376494c0cd80b10156015435e8e651ce23a14038870524222704739826b00524a1c74582a923062f0406080bb249a39da8c1c0b30cde19e42f2850107dd2f068c28212938306ec05980b1249e06ec4258e8524a6399435d920f1cf614c431986d31b31212e0dd81b3035a39a2382c0b101561af40e781d504d639ca0ddc67b0cde047c902925d06220c7c923884b230602ec92d8311023e494c0da870501c60c4415380b10156015435e927f068a06ec10881cf03a209ac8d18edb138238820ddc19b0d761d343a487bb0fe21c743bc812b06ea15942b5927d03762f028c1c311248e038c03882a7023e494c0cd8055230606d4382928d03a208443a687490f761fc4388871d0ef20284095857106e9460e0cd8311054e491c03880b3016201540d691e50e9a1eec38880a123aa497a382d2530d7a06d479c837f24fa1c145ae484ba40a4974188811f0cf619bc18f924700aa0304943884b24b6460c7bc525b86224a14923518380e20a9c35e91831e460d145ba928916dd460e0cd80b3016202ac35d86bd04d6099c014826d086e45e42368f5690970154153831101824a1c923807124a6066c05880ab109649fc8c186d308de496a92cd2590141460e35e918323f609b41335247854e494c0cd80b3016202ac94092470e921fc43bc83750da61954754528d816249fc1a291a306fe49f40ba89e0a4ff1aec35e927f16cd4a2e15480550182486a943c0b301621952941c26b1d6949e61f483f100c91fae40287eb0cc5212e02a811f0336016c425525da40a047c92980550cf619bc35e82a706220c7c92e856f24f24a040389285250e3ce4060928925062dd2944c19b016602c494482170e9a1eec38880a10c8e19547bc5289816602c4944528786220a9c0cd80b30162015435e870516ea4a1c3dd874d042e4a262f286450cb23de2943c0550e3a2d540a58f6a8e0b01c415380b10156015435e834502ea3c8c1358267239a073c1368e31042202ec01780830e0a1d32942c311054e047c0cd805500b606b4425c84b16aa1c6c3f0874b23c94a0675181ad1d1d49e6188925d023e19bc35e86790ab24a14940836324f14a06929928109de3a82940c559023e19bc33c9280a50b497493f8363250705d44f752818a022efa93fc559023e19bc35e867916ea49e62b5850116c9481608f92530d7619ec3378e931d6206b418f8f0d24f2481493dc6bb0d7a49741ae8369188549e605880b324f649e293ec6bb0d7a2df464d836f17ed49ee75881ad1e1a494c74986bb0d7a1b4c93d8ef7068a310c902c531240949ee75881ad1e1a02c436982ab2462494c7498071033602cc05580550d761af413582670052) (q (ReplayFast.packedGroup 6 0x1c492a525b88ea120c7b34e6d8d7644cc0bb86bb253239b4234846d24a73d448b6d0ed1d8139b694c82ab033e05dc038809900aa1aec050870d0fe21c647368cb523b611fc739859101c613b4092814b1e4139b694c8177252e4a840bb819f055601c402a80a10e1a1fc438c8e6d1e13026402a86bb23b611fc738859101c613b4092814b1e1139b603d82ab00aa028438687f10e321c24400875b01321aec35e92a3016a164427691db254a39b492d82689cdb1c343f887490e12200437980550052073c0ed821304221794188916d1cda0fc492952a580aa492c79b8e77029604a2951c07b01321b0c36086bb0d7e1af4133826b03b60a5423f858d016e222406485aca54301ec0bb8099055a4a7e36086bb0d7e11fc2c680b701b203542d65297855601c40cf80990d763bdc8ed847f252e39ca94ec4750b214a660bb928d0d763d7494c846523114a6e8768ed2a5333ca403d88a11e26212c0cf807101321aec8ed847f1d164a5e2c880e3062213b490e52418e1a1fc43a4870910021bcc794807b11423c4c425809900aa1af492082ad03a249c41358211028a0094186831102763a2a946c483251a4a5615b8654a51b0264241819f24ce49e48ed81bb1dee3c84739814b232f0c448cb5279853a0a9c77d526b8d76120c2c884ed033e01c48ed81bb1dee49947395267890646ba932c0e3062248720bbc6bb226605da3c9c64518b11b8621c849082ef05dc3708f791eae499406080bb1e7238c48e68f230c660d143c951cd855a4732932c6e11eae05dc3708f7908da01c402a819f0556028438588030e561d4c3c79265196a4a34791526582ee1b847bc846d00e2067c02a82ab01421c2c40187531e1a49947918633068a075412d52658dc205dc7bc846d00e2067c02a82ab0142499479c807b05561af48eb826d04d2076c13b8eeca4cb01ec38588030dc61c2440086ff0dc201c402a86bd055a4734133826b1c6209b40e7802f230a020c20e81730029494e0198064a46701f423880d9016d1b8635d91330dc1461601780868dc314c43708f1b02ee46128dcc5930af11b860bb917100e20684370829700aa14c41568f2f0182028438488010de63d7436991b9240a17948778f45006a01941fd8f54a40b028438887bb0fc61932370c1770a621b848c28f1a8dc305dc2988f5d22e2068403892050dc23b8a902c0c101763cbc8e68e28a37305dc2989205237245c403881a11ea2030c02a829701421c443dd87e31eba0ab479786d30c9618ec8eb52058a623d4406181771eba45c40d08071246646e4771c0550d7a01ec450826b1e0200a40e781db05523b8c0508033240948ce2988f51018605dc37091b99e3614c48c2cc5d1eb91b8605781770a623d748b881a100e2026402a86bd114209ac7808025039e076c1548ee3014200cc384870d10021fc4379874900c208440a2830d02760c4494541778d7644cc8c2817700e201547ab91b908ee48cc14b82b1056e0ad479c8f0d1e4603040ea819f24a6108c370525388ee35b602a8d6ca46748ec8dcd1851eae01c402a8f610186119491b80b5052e0adc15a8f0d1e4607540cf8d6c836f015435e88a104d63c340ed82a7036e3bb28c2d2370a6206840bb80710d7644cc8c2518b818202ec7125185856a0adc1588297016a015478d8f2f1e0203040ea86bd0c9e17945e0856d18c143ce3cb84909adb0d0c5e04c4581ae3b02444c6c30d7a01ec133826b016e076c622470580aa46120bbc1770e0a01c435e83451e4601ec45082b5111209ac7868f57039e0a9c6b6923b1ec135b602a80c308ca48cc5e047058a6205dc03886bd068a4a1403d88a1056a09ac0e7888924761c12622c0cd0529222635e807b056a09ac01486bb08fa10da382c0551ea23c0424080c308ce0a9c32c82598bca2f020ddc2b50ca906de050803324f1026605880b324a6096405d80c30132384474f918b0caa499a04cc0b301621aec35e8099035a483c0db865503761c147ab8f79068a460a382c1b70d761af44448c430da606dc35e86bb111202c40598655013206ac7458705185e13bc7b84889868a06ee05880b3037619540db8099035a06ac65a86bb1ce63c8c79486d30e0a35b42778f208e0b02640d681ab0cde19e428041b784b202ec06180b3241e02640d681ab037632d4058866f0d7a19e49428705068a19548e781b71eae1b4c2808f5509de30da0dbc099035a02c405981bb04b202ec0618655239e32d4942834503561c1435e86790a6218cc7b590f30296254c0db81b917fa31142b7850d0662316a382d28b1c1e462c73f409984b202ec70a80c31d8a462c76081bb196a3ad49438ed30c661aec35e8099068a0e1c61e8ebd083a114c60d409984b202ec70a80c31d8a462c76081bb196a3ad49438ed30c66030475c809924a646e438283451d9a06cc73480e3111208ac756488980aa00cc0e9888904b509660dd80b301621aec12c913324c2499a12cd253037632d48dc819b016602c402a825924ca06ac0d691bb24d6028438588030e561d4c3c792610d7644cc94b929525274a4c74552978d7648ac7918f2925131b4c3158d98a4cb4a1c12c86bb0d7a4a249328345188630f43238ed2a4cb4a2494380b1016606ec93291bb036609649298cb52372066c02a86bb01421c2c401872b0ea61e3c7699133252b) (ReplayFast.packedGroup 6 0x3c9a8ddc01100e2067c24081bb252a3c5c77d927921ff07546b6434380e23bdc1a192889b331aec35e8dc9187d364e35d8d9d1b2e19146c94011802232d41578d9908c6474c32a917102ee026435d86bd237a460a6ccc19f1b3200441578cb502ee01c404c8055249a19548dd80a10e1a1fc438c91f924c61aec35e90fea4c71aec7948f1d0da6036446380b6a49b11fc240921f2482460c923c6bb0d7a0d143698c42a48312042398f66a43f11cc78e50ff868a310c44186d3016e03647b34d99833e366400882af00e201548dd80a10e1a1fc438c90ff252a47e61578cb502ee026435d86bd230616448c491bd868a220c94f518989da015427e8e731e42038c0a58124a3071aec35e8f231ef244cc1a291831ead43fe87f8d9900220abc65a817702d6026435d86bd2312035405b8883118e1b4c8fd5189802232d40bb86bb0d7a3b4c3698c43068a3ad287fcd99255600426ccc19f002232d4240925d00e2015405081770d761af49628bc51b323b8e1a28c3e9b3311fc7914bc5996a1aec35e86d3188636641a2924c836f46f40504093854245f2008c1b702ee026435d867b0cde00442318093235e44cc8ed831f24c63b8c90f83111792191c5e24ee38d764622049c6bb012645c49238f788127118c8d74011833e01c402a801108fe46bc42580a10e1a1fc438c8f09002206dc23f8099235e212c35d859109da156493292a721da476c7344011836e05dc04c86bb0d7a4a848d780111e1a3c1478986d301b2310c46380b7068a47e2008c19f00e201540db92a1235e212c050870f0fc21ee438588030f1e1c2440086f302ee1aec35e91330022024c1a28c3d21fe310a049c6bb2266067c038809902f6024c91582ad1dc505ee7b08f2301b249b2049c19f02ee026435d86d3118e15dc2c98093016e0ab478e817b07e212b20bdc59302ee01c494c8427087212aa049c0d901aa3b12008c19f00e20154050870b10061e3c3a9872b02ee1aec35e8f67248245bc06c834503aa0044213888302f6095421c808104da024c71b52a1833e06dc0bb807100aa1aec35e80af016a120442580a10e12200437f86f30e7a11cc7b08f670da6310c1a28f1d24aa2f9c1358267005e3b9c00d8025039e09b493881f30106051417c80fd02263952948c631187910ae401878e836f06dc231846908ca46bc8b741b7833e06dc242817700e2026402a86c10d761afc21585910b1a13b48d7884b01421c2c38688030fe21cac3a9878f0e324a84784913323b6499494885ad252e0354936c07b055a02da21ac07d086910ae23f81b7836e096635d846708ca49b20dbc1b702ee026435d86bd235e212c12c8f0d1e261b4c62188c7068a3bdc75882ad01aa02da12cc6bb226601c40cf805501421c2c401878f02ee1af495f840104b24b041a28c4308563dc2960c70f0fc21ee438588030f1e067c0bb80712592490212cc3f100e2067c02a8385002609641f452bf8d7644cc38588030f1e1cac38488010de6067c0bb807100aa1af496092c7068a310c0be800300c6051495f842b88564b2a95fc099257e3b4a963c6bb22661c2c401878f02ee01c492092bd258d4afe06a92bea5130154050870910021bcc0328005178106de231817700e2015435d86bd033e120442580a10e161c3c40187e10f1e1ee489981b7258a4a2496483450856310c965c6d31ead4b2624286c10d764b1c36985770916109c68c922b239a1172963cf571e46109c8e6843f1c614a2602a81770902118c038819f10960284962870f0fc21ee435d9133251206dc20083f10e1a1fc43a4838500264b1c27683eb0bca084a963c19f08c64b0c7b552c58e16200c3a9872b033e01c48b7924100224b12944c6bb1e1a3c049448f12836f1aec899870b10061e3c0bb92c1258a4af40cf8463016a02bc0bb8071036d4b1638588030f1e118c05480af02ee01c48b78427087210ec21f8f4f1c6e013404741b7836e3d5c2158f22a5871b4c2bd52c18e1220043799298a57f0dfc0e152bd8da6367295dcef7239a387295cc475016d4ade05091bf02494ace35d843780fa10da957c63318b1315635e8c549cdb1b0403f843f08ba1af460ccc1b1842191460c417782ee026435d867b0cde1af473680b9018202ec06192ad25520d14957807708fe4ac490792b321da3b0475891db235e0c7c7348ed3256b0c443198b6ea56711fc2ac867b0cde1af47a891ff254e3c1418f8311235e2dbc3198f66a5630abc05b52af8d7638b48768e14a55b1aec75c90ed1e654aa635d925521da3ad48e68e14a4ab38b48e68f1ca4a73ca48e68e369cdb1aec8998e6ca42711a494a916e9eab0fdc2474e6d9cda067c0bb80990d76484c231925523b639ec7aa814b25524a547ae846924a54aa673d82a3232e3c0292ace6d24260d1435e842318b1484e73682a3033e05dc038809900aa1aec050870b0e1a200c3f8872b0ea61e3c38c92a924aa476c23f8e7b0b22038c276921302494aa673682a300e2067c02a80a10e1a1fc438c817708fe4a8494a92a8a5431aec04c847f0b2213b402a92a101c604940a58f70a5570abc32a52a98d7605dc04c847f0b2213b473682a300e2067c02a80a10e1a1fc438c8f0903aa49946b692a0a54f47fc73f52a380aa0962950d1db1d1549960cf807124c94a6602a800700c949561a282a3033e)))) (q (q (ReplayFast.packedGroup 6 0x3c7238cc231000e11fc00985671096030c05a80af01321aec35e8bc522f6063401280dd01ce09ac899809588c6001c0c48055012a01cc050870d0fe21c6462286331e0239ec4a68e50988b01547458e63129a3c4a04ac463016a02bc02a805b012a3bdc7398075062202848df8e46978b030c23180b5015e001c0c480550d761af4754913324723a745f391cd04ce01d47488e1104da0284019843f23de021a4a6c311244d222604c91808f1f0a9c77b4567856248da0bdc0070132030c8ec417788ee46ba04ac00701321aec35e8e9d1e36477c0c640138346069c742917b1d45001e0bd824f02ee001c06080bb0186004c04a86bb0d7a0d1461e91330ace491c319916d2305159e35d91330d7a05dc0bd8345002630f43188f5c82f705dc00380c10186004c35d817b255a46ec7a0417b800e02ec06192a90026494c04c81770d76159c95e817a8e57091c302456782ee001c06080bb0186004c23980958d761af47998f6724aa0d1461e86330e55004e00380c3018202e40bb80990d761af404a8477235e004c8c58077068a02dc15b8efb0ace22845b3924b0672253409d80e51e6e053472545678132025423b91af000e030405c918b00ee02dc15b8eb90cf619bc18f832704b305740e14095800e030c05d80c1017202647998e2d056201dc008c481016d001e00381770d761af404a801122e21e3c1a28c3d1886191c4444011800e004415b84630ca9004612c801102ee026436186bb0cf619bc35f8bc50acd30be45091db063d159e2b386bd0d7605dc04a834504b202647868c2f16ce22841888e850672253409d80e51ed6053472d4c2f81320c9c1968ecd01ae070a2b3c259241e02541a286bd02ee1aec62180070ace30e42b88c2f08d648c42ac801101321b0c35f8c451caa2d9c4508311070606fc199921113f22534574813b01fa03947284e5581321b0433d866f0d7e0c7c09983271b93070c2d44d6d84e22a0212cc095000e118c12c817701321aec33d866f0d7a4a541a28f0522663d4423592a723fe0c4418f8b66978b43b48ed8383063e228693d927c812b001c35d809522e21e3c450846d249e43b48ea48a18d76222694d8f788f1f001c12c86bb1ece11b4395d1331ea102560038095245611ac9468f22812b118c0dd40139e663c5c15a8888800f05dc00383450d7a1aec61f4007802609640cf807100aa22840038cb5053a028438787e10f721c343f8871902ee026435d8f29249a02542c892bd23050256794817709da46249619182802709640cf807100aa2284003829d01421c2c40187530e56004c15b825902ee01c435d86bd068a220c0be800f01c20954136827104de48ec72a8e2d1dce4a5402780a90119004e65a8f1d08ee4a52003c19f114201c402a801310960284384870b0e1a200440187f10de61d6c3958749000e05dc42586bb0d7a0d1461e920f012a48847894095833e01c40bb834502fa000c06e86bd0d76310c04c805522fa478c030830d012a051409d9292800f067c03880550026212c050870d0fe21c640bb80071e263c2494c400784b2067c03880550026212c050870910021d6c45081770d762f146b6807b0f1e17940038d9d012b1aec35e8645012a30f2003c8a100e20154050870910021bcc8b7800721de01947a783fb1ee135b60098259002205dc04c86bb05723ca4926929723061b4c46380b701ae3ad25e2cf1d1ece1e3c2f28d928f1f01ec050870910021d6c35e81b717820c340e7927b04d209b415f4343839e09a413691d68027067c00982a3068601c402a80a10e16200c3a9872b090222840bb86bb0d7a0d14441817d001e0954136827104de35b46e4434384b2067c03880130546120487f8f0480272f140cf848111420a740dd922b1dee0d0c1f8807100aa028438588030f1e12040bb86550c9e029c95184a90026463a6e4ced71c392f1645082590d7a3c1478e82a700f60ad41358267033e073c1369262914309640088f3302ee01c402a819f11423d0415580a10e161c3440187f10e561d4c3c78719178a372465a928f1e2d37262398f41033e05dc77d91d31b323ce26cac6051b29228612c80111e6611dc0bb86bb0d7a2f140dd8f171b924a4212cc8a108c61194909846908ca45bc12c846302ee026435d867b0cde1af432a82b5245644cc8ed8f01063e39ec771c34506222d9a5e2c6bb23b92286771817700e2026402a86bb0d7a2f144508cb524ba067c050870d0fe21c648de8d99187e460c1a291890b2146f677188a1196a05dc0b586bb0d7a46f2450c19f1dc6212c038805501421c24400875b114205dc35d86bd1b3a30fc04ac3630585001e038805501421c2c401878f02ee00b40038005005e109c9318e37087209b404a4bc5a3f232d4771817702d61aec35e847f23062f148de51f9833e3b8c450884b02ee3b8c23f80b5015e1af48fc826b04ce073c13692631e264a666cc8f0ca4c701c402a80a10e1a1fc43a4817722f20844186927aa3f33b8c0bb816b0d761af48c18d99237b47ec61f4d998d764af2450c0111dc605dc03880550d763d046cc819f055601ec45080a11df61c343f88719237a46ec8e9c0990d76164427e84ed254946f600881770d7611fc8ddd2bd1e713b8e7718f2789024a52771c19f23760a740bb86bb0d7a3b8c240864f0caa0ad41a185f30806) (ReplayFast.packedGroup 6 0x30ea54ac6c305223ad41a28eb9236205de35d86bd150209c470a404b81321b0c02581771dee0d1454a8b6f173b2d9c5ce4b6f9df63bdc78286c30d821af4148845d1c3a10fc1388a7e952b3ac40bbc099009605dc4448a9516de2e725d1c46524312e7606791ea96df1b0c5b3c24105192a5624186bb0b2213b42c685930ab249e436186c10d7a0a4422e8a95068a2d9c7998e2d04e22a0c540841f14fd2d9e2328b671c4a031493291fd1c1d2d9e2328345019e01640cf80710d7a02fc21f80a124ca29fc384827104e6200473b8edf0f2e056c022848f07e201b254ad2791e2e388478e80bd08ca49aa444c719008201dc06786c30d82059c120806d051a0244205845886870d0c05047198d861b0435d86bd0522117438c834513ce22247998f6104e214c454049e78d860a4435d86bd1c4a38c429881b51501222635d86bd087e29fc60982710a623ce238cc6c305221aec78b8e211e463c74298843f152a06d61208e1882ef0264025927902ee031c02c819f00e23ad41a281d5036a0d0e38588030ea6095411ec26d23d506d676284650142031475c41778d7e026436086bb08ba05dc36182910d761af475a83451d9a14c44fc8c131502020470a404ba4f2067c03880071bce37e46f58def00b20314232834503aa028438588030ea60954136827104de373c6f18077009621c4064808c82ef120c2d6858c813319ec3378679013205dc74981b51d524a0474785590da606ac18f8e651d42140418884ef177d06d605991ae82ef05dc00382451be905de4f38099016202ac33b866f0d7a06d40d6817704d600a411e888910e108f635e8099016202ac0bb826b0052009400d826704da1b040da81ad239a2f9c127867b0cde2e7418f89e700e2066c05986670cee1afc33c823d08ba092430285dd07d2102c35c84e306862e8c38c8e6906223c1473692ba8e330dbc532922f02ca04521a1cf671c6e3df421f912e82ef2e744f3867b0cde0c7c1228176836b19ec3378b9d063e279c04c819b016202ac33b86bd036a1c641278be7239a099c135826d00520d0c2b38889849218148754567800e1aec6f38dd71c1243dc70083110acd0d0e03886770cde08f4124860506851c6638c834511122d9a38ccf291dee39cc188871896cf1aec35e8b6f16ce18cc8e74b9d813206ac5b6c24510e1279e9438098929b05d461e4871800e377a38dc6bb0d7a2db45e1817513cd05de0038deb068a1c6a04cc177000e02620bbc071129a1af40bb807b055a099c13691cd17ce067c5ee824518890d0e360845d06862e745d188711b252e8e5d18be318bb19145f54b9d9e260c4435d8f6724a6473c21f8b9c988b001c11e8df497bb03648c6423d800e38242368de700b208f25d1c6bb17862f7420f8ba2987b1af44f789df06c627825e2c0d9257125360bb8481055a19521a1c6c108ba1aec35e928b1cfe383c21f8c131a320dbc5ce423d800e379c6fc8de31b9e0a9c01b843f017e05ee8ce808682ef05dc0bd819f24bd05ee0cf9267002505de1a1817724be08f433d866f063e05ec35d86bd068a25347808e7b1eba01640ea80e306222dd45b786d30c8a3d5c10c847f0b221d3427687bb0e3a04aa4a6c67b0cde0c7c1a282450e352226438837f114121c6298928b06223c3238dc0070d7a379c6eb92b51c1108f60bb925f0cf619bc1a1831f02f6001c35d8deb1dee39cc794805901c60c4438c847f0b2213b4095871b0fc21d2c11e8edb03a2084238cc6bb1e464a142b3c6d3179105de0bb87191d3905de0bb82b10cf619bc1a1831f0d821aec35f8567090221c494f858d0b5a1af41a28867113a0da41bf887890e305dc158867b0cde0c7c360886b01a202dc03b845d0d761af41a288671106222c43e928b083e0c44780486b8cf619bc18f80070d761af46f38dd721ee3b8a2b3c177056219ec337831f000e1b0435d8deb1e363bdc73980d10622120405b807710e221b422e841f10d50d0e1a1856724be212c44483430ace476c92f8ed3129a3174927494d868a476c35d86bd0c6646c461e488986fe443a165c2cb016d212e00386bb0d7a37d470483450c6630f48ed90f68f1f1d4c0038de703aa0d14318825a8af71c3c3f087b90af6476c791457b800e37ac0ad8f1b1e5211b474a86bb0da614c42bb857b1352143c7904343800e09146f5417b85461e3a04cc2451bb502562419294800f1aec899894d1112253404a80991096460400380991d5205ec74b8e9d1d2601d423683430346004c386d1db1cc90d0e060807b000e015435e80a10e121c3438788010fe21f8437987490f722f147328311068608425e2c0c1000e02648ed8ea30da62f140728e3b240e05347504bc580f6001c02a8bc524e20184748802d006a076c01583891d352f16003809923b63a8c02a8145027604f418684ed042215e475080050a4a0192444ccb5111205ea4a6c481013246040038e9d000e06ec38cce950c62062204ac6bb2266159c04a80992302026435e817b00f60ab4133818d859e02da0bdc00724bd025600381890d761c6404a8cb52482487c319913308e63d4204ac0070e32253400980b5015e159c04c86bb0d7a212c5e2917b031a009406e80e704d644cc04a847302f52f162398e9e929b02d405780070312026435d86bd08ea496c23d8e9f1ea20634319802504d6)) (q (ReplayFast.packedGroup 6 0x1c404c80070d76067c93c804b04ce02440d690ed036a37d47808f2f1eba3d4402c8469018a028438488010eb60af48da8f2e836b02640258267012206b40da800704d20af46f3426980e2067c04c92790096099c35d809121da06d40d6834308da09a415c82bd000e19ec33786bd06ea0c7c6eb83110acf2dc41b18bea86eb06b48ed42b98cee19bc15c824b0c0a47021a1c0071c120af60678167038506d635d90ed035a49e40cf80710cee19bc1bc81b508da09a415c824b0c0a0d0c9008f0505861d8c3dd8711057a2e8a1a1c6770cce090412585dd035a0cec19383431b9636ec6e18beb0c120c448ed8e8886871af41a1836f0f2631521a1cbdf0c8a2f8a15cc0071bce46dc02c921a84d3001c33386770cde37bc77d824104963b7c30285dd1e7a179c2e58db0847b001c35e8deb068a4aba0dac3790d7643b40038e091e823d9c067824108ca03142b7870b047a38da048c04b000e02446fa8f5d1eae1b4c1258f5d1e0219dc3378566812309a4133804b0132001c2bd82b9012206d4700824b1e1a19dc33786051eea179c8e08c5506c6370a0dac46d24f2067c33d86770cde14c436988a1063e06ac0ae837500e2236c35d88c5036a489405380a103961c3c2c987e10f7215da15cc2b9068515ee003867b0cde38247bc85311142443c18f42698096001c33b866f04d237d47808f5d1eae1b4c12585678c0a3d6c2f38dc284d30264133804b000e19dc33780910af609a46f38f0d06eb092c30285da84d315ec1bc86770cde01641ba826904960c9c30285db1eea179c5f28c5484d3001c87b8e010da60c9c2b3815d03561aec4d4807b000e1b0c36086670cf61af433c813b004a03941348dd309ca0a0c6a4830b02022cf21bac46d057249e40cf80710cee19bc0da80b106ea090412586050bb63bb4718871984ea02f48bc45db8a62364a1bac00721ee380491286d301421c3c3f0877b0f720dd4961830d09da159c0ae81408af70ae41bc9279033e01c400386bb1c123c4c7bc8167048201648b885310ade38dc0208327178e0c4474581ab000e3824067806d00f61af409d802504d209b48ba840f1ecd15be77980bd04ea1c2a15cc07b000e1af46f78f411e72033c0b382410a621b4c15c801b008229dc13442b9800e37bc7a08efb0d7619dc337806d049647846ca40918132099c003834301220ae46f38ef711121cbc2b7409181321b0c133804b0cf619bc05281ab063e02442b38241051a47aa15cc0990096099c1a185db08da0ae433d866f0af601dc0648719063e159c8c688888e33099c236857b019201dc0258099057202dc38c884b0e5e222238cc0071bd611cc444457b80b202641338343009649e40cf8071012215bc71080bd0af602822edc0070d861aec35e8e091e5247ec7bc82410a620a34779848784de2a021a1c0071bde3c5c1a1888884cf3b0424386bf0d8602641c1867b0cde1af413381b3063e3ac473483110bb51c2e789805922f1176e5b8894d1141121e760804b000e19ec33b866f04ce3ac46ef8ed323b60c7c73483110496181476885e70e350af602b91db1ce1099e02586bb1da63b3429892bc8427016410941b580f61b0c35e91a504cd012e04c86c30d7a012c03d82b504ce09ac0ed8295036a0324008804b056a48b20dac09900960ad491686c300f60ad435e826704d6076c14a8871018e0042025d2870095024604c80910ade21ac1a1871881231b0c148867b0cde0c7c00386bb1bd63c5c77b8f231ce614c418881b514e5012e04c9279033e01c400386c3009637d47808f1b00b207541a28ec1173a024212ac0cf232105de06284670141024678d8f2f000e37d436186c10d761af41488e2904e202f45408255150a1d4c401870b014215b47ab90ed1ea2117453f8487088e29f42058f448097026435d804b02ee43b406b82bd068615bc04880410bb51cbe02080d70bb7059c8c8409181ae1aec876809924f201c40038de710d643dc02c81d50f1e057440187470eee024490188a0812301dc1a2819f00e2001c333867706f249dc186813b004a006406e817d0e5e1f843ab825504da09bc0488de308a6090c19985db041915be1a2809924f2067c03886c30d761af4148856f13ce09c405e8a81107e2a0c29884231e1a02840ea92448adf001c35d86bd21ee35b46e74343868a035c35d90ed000e1b0c35e86791bde3ce4298888302ce09041468edf150209cc7128041012248f4036841503ca392c7968f3709a2308a15ec0d70d7643b493c819f000e37ac78b8ef71e460164235853102ce47c40038deb02ce1aec8768f2301ae01c471080bd01421c3c3f087b9038a164c2b98f2109da13bc739813d004e439a0bbceb10d7e1b0c04c8383009611dc93c80710d761af402c8a950b1a05dc0668eb5068a07545f3887117863b242b7834317e20af412a87550fe21d24108836916ce2a125f8c4770d7a2ff420f8bf108a6127c75e864f17de0fe42f98ed097cf026475c456f8cf619bc35e842317fa476c18f856e868707541a28059033e01c41a14bc38cf619bc617417780b2067c03886c30d7a0a4475a834503aa3ae40bb8e1504e202f454182550846467a5b7c70f01412a5604c8871152a3ad41a291b100821afc36183830cce1aec33d86770cde1af4450831f02be1054120824b0bc23af47568ed10b9a) (q (ReplayFast.packedGroup 6 0x10626fad1510f6537be2a88dde9bd71f043e182510e8a135432d86ae9bcf16ec2dc802a9bc712ec2a14ddf8d0e1b426edc3570da1065e08181969baf0b6c1a34dd383b609926e7c07100de06526ccc4b50a71365603a846d0f25364e03b80c9016d35b63678458996b15442a44c55809a023a21ac435086e0e2c0e64c458346067c0d3903c8fdf035c3f74c3d853a0aac7cd4c2f835a035c95c4c138e2a1bfa5fec03501820ff40324039817a110c01c808697e3010404746e98b0613042a145ab835e03b40c2453f8a7e1ba22d3c5ab0d8e169a5f3c32d02852f960d1831102452f0e260854d0afa150a5e0c0e7035206125d1c38909fa23123f0c26f0fc12e76277812a96db00cc03245ff8bf617fc3414b678b821a0a5aac0b103852bf61ca83930d052a568c9821286eb0c441ba919904212a1623983e8950712e427147518ea2096a540c47f07dd29fe20483e894fb11a47f44a77809e03941848a7382b2044a12cc1ab06fe0962372c6e523e928de3aa91c306e9279e05d802f00c11f4e2ab86d084af074c12b87d303e9270625c81e4929b0e3c1e848c588fe0f9a450c55709c9222623983e690df1794877486b80520f3a425c40500d120fe3c990f290130094106480587120fba401d1930125200637b80648b1712042c547d5818210043ea47f989da17941f747f18d161a1419f47ef8b4207223f6c47307dd1fa607581e48fcf0e2420483d08fcb0e241e747e387120f423f0c29903a6471c12b438f871e0e3434147db80c2465438c47d588d212423e9c7410ea91f3e05e803704ea1f3a3e8c0bd0536074413a821123521d6c15f8379221d0d0e0d383428f9f01bc8e5417b80de05ea3e3c059178106de02c81b68f8b446428047bd8722447a0dac05903691eee0398afc8f73030c7aa47b588de4b0a3d6c68522251eae037918480cb0154032406180aa0182033c05500cd018e02a806282f301c40bc421180b20842043c06f010d095e039825682fb01c40be408380de020a214c0750851085602c82148433016410c421780b2085a095c0570255049602b8124824f015c093412980ae04a2091c0570245109e03a8426810b01bc042425b80e6096a20ac685082909560ae82548f471fe43f647238ff21c8a39ac8050e691e6e3f887d08f2b1fc43d547418fe21d023c9c80123451b7e40086de8f1320043ed47878f121e1a3bac7890ee91dbe3c4876e8e771e2439d47278f121c9a3c7c7c70f891e2e3e387b48eff1f1c3d147398f8e1ce23bec7e70f9d1b9e40486e68ef71dfc3f247778efe1f523b1c77f0f791d4e3bf879a8e9b1eec3f147498f761f4a3a1c7bb0e851cfe3f087b88e5f1f843d646e390061b8a394c8030f151c6e401873e8cc71fbc33146e78fd2198a00ac6e700291b8e37180148dbf1b7c00a409380b2024a38cc0e300ae46aa388c69b22d51c3e03d91408e1b013c89b470b81a64392384c0d7220510c603e84308bbb1a1c2ee430b8d160c2a219c07d086509ae03d826a84cb01ec132426380f6098a1a5c6bd06951ae634286b889cb1a2427245458d7615122a3c6bb0a8d152635d85488a871aec2a1408f80ee023a046c0770119178e34385e28bbf1a1c2ef45e18d0e1782275c68909d5139e34484e689c71a2427144e98d1213a21a8c6bd06a10d3635e834c86931af41a446e980f243520c3c079030d061603c8184831701e40c5454b8d76152a096c07b025919be1c89116800f001c6fe45db800e376a2bdc0071c0915de0d5815d027515be0d58155233515b60609206890f06ac0ad813a884b0d6c146438187021b4220ac69d0d710dd60cf805906222d521a1c343243a04ac2b6871d04d20dda1a1c56b0ad249641bb42bd8b1a163c260854884d31eec3be41b5854e067c1a2917d06ee1d243f8877883131dfc3ca409590021ca2009c013248602520bbc06f017a09d401b8082812b004c0bb8ec104d208dc12092430d7e1b0c1c1917b012a19ec337831f00ea05ac0c492791142109492891811d623ab418889c123ca1d343dd86e91c7e037c0da42b9802a21bc3a64269a48621c2133c02707a506d601d801482ef004c9218b6c825b1af451b409580ae01647384013800e004c04a82371bb50256009823702ee0d140968013196a06d404a822d000e37bc36186bb0d7a378c146848684ab06ac11ec31902750256003809521ed06d60038df5047a38220bbc013196a001c11b8dea825b08c400940a1835602da04cc02907a5012e09680f6802702640258e9d0142004c749927902ee06b400382bd1bb505de35d81ad1d2e43b474f80c508ca001c6ed80cf00b201d41bc82411d2205dc0d1870c82ef001c6ed91790e3209b48f58e10802702840258e9300b23a7403a809924f2004c75181b51d521b4c0bb80071bb6199c33b81670482099c0488e911d4e177474d85cd1b7505de7548e9d00ea3a5c0c48e9f1b3203140bb841f0e1220043cb91070b2a3a820dac1b51d263a5c23b8ea323a2004c0038ddb24f2059c1208e9104d202f4708804104a909a60e880591782475c2f2826f04d219620dacea323a2004c749805924f23a5c0038ddb1d3e03140da816704823a440e88bc124461794058865084d30ad474a4267800e092c6ed41b580263a5c02c8ea302ee1c24400875b018a46d2050c04b1d1d024602384148097) (ReplayFast.packedGroup 6 0x21a88cc5730e3f1d8c38f46ed8dda124a88bc1d10421444e41984aca21f1a4c35751078cfa1782881c6db0da20df42d450ff83aa1f1a87bc2a123e943ce0d191968ebb1c6c3ae50e584ea475a871c6952416452a42cc859043d43563fa87692295419612884daa0c71b9c3f950618b6e177282fc2a7232d416e3b48302a0b3155c70c50578cc219742784e318972155c718503f8d1e1b5280dc1d120353b9e0ce8ee687030e04358503d8202136a81cd2750581408e10c91990255407e3b482fea0370a6c3e350078cfa1a040f5500585da400e1ab834a9ff7074415482129ff3123c400c8010f31010602080c700d91e4600e80230052433c273478d8f1a1e427fad11b07d13fb624083e89fd30e2c2184fe58a6205f27f0c1a705564a0a7ecc19d01c604aa7eac057034a0dc27e8c0c9011905560aa813c9f9f0a8410c4f9b855e0a040f082649efb03c427c81429ef3068c095442d8aa210b437446e58c661b927bac3c9009e17827b8c639174d3dae6988641158d34b631c8d2c9ecf035c2d44f618c7234327aec639130128d631c8a288b8b1d9c3b786e70ffe171435549d793ae3d7447c810114693d7607e81031315275e49389d701fe2c9a7adc6bd06a61b427abc4b91eab1a943414f518db644923f6c7ed08313d0635285009e73196c32e8f389e5f1a3c35548818b6e220278ec2eb02120c2a78dc02b219e139408381c2875f0ebc1e0802a84cf00641334f0d817600bc0bd4f0980ee01ec1048292952b2a54032488581fe23a2440c617227921fe05780a300fa01dc784454b815e02ac03e80790ce6163c2a548758fe6435a40cc49f0b59198e331877f09a50e063fa8769043d0b86786833b10ea0e044488f1b107a0ccc41d833910260b8434a88191082210e2908821820221b240cc81b108a0ccc41d833910260b8403c8821103203f40ba82ff1fea1dbc09087ff1086438c419884690db0bfc42cc76f10a71ffc357481d85b203f417f4819803e005c19c833302250e0619d88751e1a0e04433869500fa007c00b807b06720ccc40c885505b2044c41380fd05fe1d9c3b6876f0f4e1dfc3ff90e3110a207443f881b110620cc4408515024212dc2798ff91ff614c47aa48338aa6386240ec07d0a42135447484b511022f0c441481788da48121c0c33306723cbc78680ab0146007c00b811310660df40e28f1d102e0d147aa88150d12154c1c048178156028c0e2837d06fe007c00b811300f601e440e8853102e03f4722900502ea21b42a68380903b007c00b811300ee01ec03c8f5702ea3d4440e8fbb04ea3d0240ec8151036207407e88589e833d0480d8311045a407a7abcfd320724194188827520c608b482f483386720ccc7868f571eb6094c4194f5b803e005c089807b201e204403d903f029241ea7abc01f0672005c199811300ee01e47918f5b1eae3f3a7adc3390666007c00b8113068a3c8a7abc27104e6416c11d90569eab01dc03c8fb304e209cc803823b20053d4603b807b1fc2063c8114f4f8fea1da41714f2380f63c8c7a7818f201d3d3e03b807b1fb13cbe03e8012810301dc03d807902ea02047978fd504de3f4a7a2c6070bb93cb628d8857896a135240dc07d00f2153c79648159e8a215c40a81031035215e07f80fd10ad3d164088823020220a27a0cff9068a3fd2474c4b30a12135243ac89710ea0dbc4744f3d896a146c0808f3989aa3cde17f8f338ede1e92797c07700f601e47e8905f04e24182796c4bb0a913ca603b807b05253c4e1ad8f129e370d6403b807b1e353c8e03d807920b13c86149823b05213c7631d8832909b235c31d884c9e370b341484f17919e18dc46b4f1383fa0a4a786c8911e1a3c4c434836310ed3c4e1ae88a49e1b02ac00f8339027522961b788a49e1312b422e4f058abe14d2780c07d00f2221e260854890fb063c7ee427b90fa18f444341e98ed209ec18141e783ce07a43414efb8ab63bde3cf87c10b313bce039829906e13bb602c81d10dbd29fe1c48a7e9dcf038c7484ee3886610dc2a88e729dbf0a9c0d391e89a13134421d8d089db707440f945798b2a15e276bc0d5035a02da769c48107d93b4623984a8808b01140364ecd8c1e33ea764c63f1b753b16306860919ed3b066dc863f15993af626184fb072a1a0a75cd0cb04993ad621f843b1f7d3ac67e2814b1f613ab606b80c91f8529f653e8fed08da3f92754c6330fc129f62328a7c9d47013c08c4ea18c0208a274fc6d70da105e60ce80e302f1020e5c180829d3b030c2328e909d3718cc3254e978182018274ac0df01c63eca749c3870dc61bd2748c057256d3a3e029802a9d1716f4744c6a30d053a1605480a70ca939fe0d780ed028539ee23f83ec9cab11e472a47838ed61e0a73bc55309c539ce2608544823b039c0c24117823a006408b4e718736134a736c4e31cd319f489e4e6589760792731c4bb09c5396e06684aa9cab0e441f443d58c461ae21e5c3cb003a0f52728c55f0b31392e2a784bb09c9391e17391268a7715ac29d4e3f896609442694e3b897613a271bc209061538c61e184e88cb30adc32c4e2d877a38a625c84e69c4b159428685989c430ef42754e1d8db6169270cc4b909c938561e185e09c231dac10f4e0f8a0e45a2704c5b92279381635281330a0138061de913c9bfb16ec0154df980d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7603a8e9ca62f1a543498b7aa50b4a1422f5315819a12b2989c2ad04c94c4610285dea61f0e2c219530d8d1e21b27b5cdc70c762b3a54ecf6b0c7218ec54e5159a2b214d2985cd970c762ad2564cdc50c762b3254fca9f15914c2631c8d16a60f18ec53c46198d46088c2db86190c094c1633986b8a60716ec2db8ff4a60315ac81f4a978c7618e454b52ff8c0e39b297ec60509020f9a906c1ed24194bee31d8ab8a5ef1aa497b52f98f020dea97bca6125eb4ae46e25019838e40628a9c50322a54bce35e802b05e646aa731c54f1cc54bc61c590f8a5df36cc3078cfca5db36cc31f8ac6a51f4a3c1814ab79a3a190455b4cdb8a1a148c66d52e78d7a4b9a6b3c55f1acd4bae35185bf0d054ba62b5855f1ae94b9e1768f56a5cb15ac6b752e3895e1aba970c5111add4b7e2a784bb09c6392c1c58051079d4b7607c914aa5b716ec0fc85dca5b31abc0f6924a9a5f1a3c3488d2ea5af1a843414ba18c722e8296ac6a323554b4e2a784bb00a6013c27452d182d60d2a967c10109a94b3602983d0a59718dc694515d85b21fac8ae52c98202498a963c0ff125d4b160c3834ca5871fd407e905aa5833cdc26d46d58aca1b52378c60d0a221bc43574b418a322d0295fc5b50c8a17a2543c63b150d37f62f185dd078e37f294cd29921a14af603f8198a57705ac0c952a58f4a1c9c0a74d338d224a92691c2d905f92a7e31c863b153d29a631d863914d12a6e23e80b695332a6454d4abd86a60bb41a54a9b957a18fc31e8a9a957b2af43208d2295932b243208d32953318e431b863b15312c6e31f8ab694df29bc3208b1aa573146495bc10324c54ad628c9262a55f18f465352ad8c7231ca931cf3924c54aae68d8da10c7a347268dc6390c6e346a954c63718e9457e8af86aaa54f01fc14a52a58c121ab25a5cb190c722d2a951d15909b1454e2b29152a5430e4423c8432a53f18dc6b7529b84020a3251ec50714794a6616c8adaa52f155c225847109c612f425d84369bb71af46ed5295815210da949c21f05fe0b645b5523186b248c2948d24b0d5d4a3e8af86b0a51b183c587528b8c1e2882942c43708e21182025c107009533ae9418ceb0a5226aa941c5230a4e25ca940cced0a4e25d26b3c5651acd49f6073811297832f042d44d718a4614446b8522ba456371293dc027003a046293cc6371b75128625080b68fef1a3c3fb4e9f8d0a3a7a93bc4c3005532ce65986ae8fef04043fb5275873210da831c5b50d22418a911c21f22be1ec2405d223101549ae1dc8880a4cf06bc932c0ed030d498e35791d58fea1da412891d4a4bf198426a525d8736178292dc623241d49663bf9258a40b0b3490252598a2e135292ac2450529494e3228cfaa4a319146ad524f82060404481524d8a1a148c663524ba0b61fd2923c4c50d054916081810111dd1e0e3c1837aa487031441f48fd86f623f43564e0f8966383a640c63719011efe3d787bea48303fc3fb523b8c6e2cfa8add15b09b518d62da86450c6948e62b28598a46f181430d83e6a4630b3414a522f893e1692707c1031c1d48b630c85dca45718dc6dc4e0f8d26383a86ad0d521a1489e1e3922584161782911c7450f61488653181031ac1487e0d480b6a4331dac8a552138202040c47b521184021782907c2010bc5481e10085dca40b080414a520380d605a2900d1df14c147fe31285e2a3fb479465851fb83c20acc13551f9820640528fac6371af147c6073811aa3df145c28c850319bd47ae2868984a3cb18dc65451e3835207228f0c2cf0529477e31b8a58a3bb18dc6d14d4d9a9618dc6a651db9d8e165476551d98c6e35528ead15909a9474e28b8519162124b628c851b125947465a691cf8c6e2d4a7fcc0c31ff13b8e23e8ee29dbf016476f457988ce15e21bac2a706e913d634984f4a23f00dc88f516980b245a27f2c1a11fc93d5e3448f56973b06945ce4edb80663b6a766c6091d993b4606c8ed08a7712dc29d47bb85461eea3dac1a70f69467e232919ea32306c48c8517d836245f22a5c69d0a9505560d581549d430adc75047ef835a1fba12cc0d504b11eae05d87aaa39b1aec35e818b004e45fc059843700253c261ad8f088a7f06c429f42638566098a8e5c483056a02da377c6ef21ad471e30a86b8a383040447451bf81ca006401383d120b20f3a8dec47d056a194a7e7c1d51f9d46ee027811aa36f46dc6d9863d1a6146de31c86371a4913d628384b309e923c647988f10a3a240243ec87d20b93b162a984e4943f2c346658103143d33d667c8ec519e9020e0178082a36b46640944bf183a20a9c10840c7818e2fc20abc04301ca055c08a51b18976151208ec1b1023946be05f846902f546ae341838f234b16fc01551a3871222228cfc3870876109a8cec5f31fd91c3e0f0870e810702ec0418060a32311ec2a0858c9d2f00c474b465183b208a2327c64f016a194287ec29d018a43f28c7c71b0e8d4636284850f0a2a35428c5c1c51ea2070a8c4c5b10c12418e83186aca30b1c0c3a081f4a307155c27444d3896a134a8bad1750ff9201e40386d4a3031d1c109516f848e45ba8bec541030d45ee3438f50a2eb1e3c2ce517184ee07d2879c29b21e545be11d85dca2db068c82f516980e6075437151518d4a0c7a8a0d13d226f19f427451258aae12e4274511f84ea) (ReplayFast.packedGroup 6 0x486a8b4c2a122d1508601383cea83f00a401382f7071d06be07681aea83b11e41c883eea45b179c7fd874f0eee18428c0c5b724590c4e02b8059062545a68b4918084af18bc12b541b82b25066072813ea82f030481c80648133014c04c820ca82b119424852d9a5b2178aa09c52725215046029820ca81f1b5c20a540d844202daa05c35506152aee07c8ec4955703fc26d4aa58cfa15142a483992655242e34086750a01241e552890b0a32241a488caab1576146c4884aa58a4e148455254098aae11829d1c0532745396e2268e5aa80f1b5c35c4e3f8a0e38fc8ab5405818a124200ac387007e005293fc05524fd500e2fc8a7e8ecb031416084910ea61d92a00c07b056602da9ffc40717454ff60ce812488630334238844d011e007421851b18a9e46c29fdc0c100c94fe637c806284af172412b53f7a28e064a9fac10322954fce29393d0a7e3155c27152e38a324b8a0a3c1471f291b9e16d86e6a7df153c36853ed811e0a5271fce3f0fe90ae60e882b917e148161ac9204a45f1554917511f817a447a768c40d1da14ebe2a693ae82ab03940aa53eba266004a1a1c0570685205e03a8816a38f1a6c8e353e987ee00d403152f98e961be4030800504253b9e0388ee68f071e0c10f41e984f207a497c42d185a20b2405b53e78aa616b279bd1c105b63cda9f2c20120c14f8e021806ca7c3088430253dfa27a4b6c1d753dd8206087a9edc35b0da10f3602883cca7b3035c91a53d7a2ca4f568a3821ea7a70b6c9e8c0fd10d94f3e25a80ff279b13548a49164a7970ac476b531185e20bbc2db83d9075e4c4499c53c99b8a18e469b53c780ee01f422f53c580f201f42a453c39caa2a1422c53c1826e4efe9cd8500a77b08b418f5247a672491a9ddc3c322794ee639691c31fb14ede2db93b58d46088c97e53b38b720ed489e421b8b7607e410d82ef03d52e36118831e92630d8c4984b2d971a2cb2974c5bb03f617726b5d2e91ad636329ccd39919754cc63529330a763149c68553af8afa39ca8d5c4b923554eb61da93ab897a13a2893c07900f6449a9d1c07d27453d5635d93391ea94ea623a858ea74f0d745704f5589823d529b9d37307cd151e15e8546835f06bc09e53a5835e03b409d53a3871600aa9d0d0f90b720e2c2f0539da73a40529cfc0df02494e7682092b3828e3e4a5d6d2b300252e365d6852317194d860529360a73711fc1f4539998c64e5e1ae8beca72b10bc22c4b99898a03da5c8d32b0a912e365c68b910a322e629c9c6a326721a0a600d38118012d7e1b18b5ea7230e247fa531d87124e3298dd31d26354e3e0788682a48f1a94923538d85d20bac015533985de4ce29c5c0b307d14ce6178802a92e325c44b68527199125c6290851912e11b9615486e4900f1a3c4034c0198020dbc5c3524d891616726b5c5651ad52d165a2924d267235429c4cf1d06160ba401553878d4a1314178868296cb0d8c1b48b64965b2cb45d9538586ba25624cfc55b133d4e0e5f9836f16f14e061b4836316e5328e64c855f19454dfe07480eb0d054df60809152a6f706b42c7537985b60b645b44f4f9e9e1ec29b8cad306de2b8a405c80b207d333628a898e932326449b8851f0a12337a4c6cd61138614246c14975931a14742908974931b3334294898ca6ef14742948984a6eb0bec26c53738d4218124c8cd431322144c668537192f214144ce536f844613ca9b6c68f26d71a4c6c253698d1e1a545f553678c122d429b2c38907d5182e3058dc089e71a6427951438ad612dc8a144a3874a128a9b1cacd03de2d5a8b5c69b0dae45aa9b0c0a90b21128e1d18cc48937128c24d80b69adf26ac28a8d6ea6bf14342938996962b18f458a535d8cfa4d6e25e92fca6b31a8434191a58b7a46922e2c6950b8913ce3d384b70ad613cc08f831ea6af15ac9685355876213a28d5c6a123554b463fa879f25a214d29a9caf513822bca563c63f0c6e2b1a331c0c5053e475a2e2c2d90dce198c2e287f305fa1734355515d8d2a45729a8c5210a0e2652997d32f0ecd4d3e1d283a3198515ce5b7873f0ae54d3616c810105fd20260278808a5db4bb431d8637157d4d2e2af85651ad1128624c84a0a69303e426d53478c4e10529a2c55b0b314d0e57e83eea683140423f858c9e6f040479b533f8092046299ec2d91e794cee08092c0a673149466853378c42105299ac0f1027d4cce05984aa8bbf080c2ef533189861a0a997c7af0a694cb60808302a65711ec2194f2d82023cb2989c1db26254ca629092c894df16dc2ef45978b2e1aba534ca6914dd454609991509e0b011c1264e898d0e16dc7444ab7896a3c1254bca97156d4c9610285e2a6470ecc2f04b45968a49328e9c5190a3a14844b84bd19aba18ec5544b458a36147c6784b2d97a2145c5cc456f8ade43c2583cb0716222d1428b8b2c960f4c8c8e98523160d4c8e585851d16492eb65d6851d172149364d889790a2e26428f7d32523de49349915327a6320d22992d329264e4c92994cd3d1aa2144466453278a0e147466b532599e214146ba53239a86142c6684be18d1e1a543488be0a64316ec0fc85e096634c84492851516614c86293850d124142ee2af8645083e42ea98fc34b069a01ec98c531d8a4e1434291896ea6374c6c28a852919ad4c6e4b8851113294c6617982f50055)) (q (ReplayFast.packedGroup 6 0x1f4634a920b1a45113622680cd285516c631b897485f73cec7778e330fa23c3a01ec689007a276c17d80fd14710bee344868b165500f601e8a43143e00f447a82fb0d12040c4c742fb8d121a2c34389d70d0a23cc48088f111d6134426783df11f616c434886ad23121fd417d87cb0ba1290e345892a93b71a143458521020203fc4ed48f58d121a2c47a8a430a4228bc07e8b20830f3d2c0299468807b00f450f824b02ce3b3a042c3fb08023d1a01ec187154e02140a28a1f0d0e1a1401e83fb1e9618a42fc85f30486091c2f28efd1e9a3b847958ffb23263a5a01ec187154e021450f8689007a37647a5403d828a2a9c0c3803d00ce1bcc8d480850d0e1a1434486290bf217cc12182470bca33246ec8efc99931a24664821303a23b846ecc4d1199d3326154829b1e7d2c1e0e887d58536084a042c03d0cca19ac3ea808502ba1c2428091a2810b1a2434383cb08a603e43658169089610e40a286c50cd611cc8d18ba328d616a42a184ad24ca02e4a1b80610dea1c040428e128fab1a2434383cb087200f407c86cb0d8a1a1434594690036005c026805308ba19bc72a87d502d216b45d18b0718aa33242008ec2999333240818a1c8fab0cb40a28a1f0cca19ac0ae85011bb2100403386f30dea1bf438a91a90e021d4c3ea8e6b1dde4e7c123809d280a3b723eace35046217e475087d51e7538d633486651c6a093424186049c6b17942f982470faa3be47fd8f3e8fab447c3ea8e349bb317947b18ee51c5617e42f982471e063d9479882a9288e3fea553c1871cfa3a346f884d11bc21a1c3428a1f1c0618a42f2803d0d9a1a241968239048e37946f680590536074410987470e0251d41f98df71bb2373414a8275223e0e845534dd988e61b2c36280cd095a12a42268df300ea0e1c37180df01c237546ec815d28e239fa746ce7d1bc2061c3438685143e380c31485e50d120f2c21c8239048e37946f6829b03a2084c3a38701223e373402687e69cfb287c1218e02807b287c3438689005a00c401e8e030fce37c2684cd4f18ab476c761418780d6061c62a861f065a03e40b483f10d961b14204840d0b5a39f468484391d963aec6ee8ec3007a476c2338ff89cfb1b2c33584fd0b1239fca0e85489a131b2c33592a10a86499c365866b0a861a247658ebb1d7e3a3476185311a11315650f8ece8f53113c1e9476188a63152295c4072901061e295818700d60fc40a28a1f09fa1d8426887a90062019c37987151cfa1e547434e7d87e200c403386f30e2a10243ca8e788f53380c2048df08ec31d8401881870a5613f41f881450ec2019c50f86f30e2a1e5434386891d0e10241218e791cd6173c6aa479583464e7a3b0c06b030e14ac27e8145143e380c6ea840d0472090c12380df1bee37946f08ded0ec244845f24761818a0a6c34386890d161d846aa8b2b03de0b02295c1870cca19ac0ae8500830f517c1f881450b2651fc2d0818727fa14ac3d487950e5e1c543cc86f928ca01ac1f8814509fa519c73c8e7d1baa520e06193e8a8cf4e7c04b809d00d212546fb53fd80d651fc2d081870b260fc40a284d11be23d1c01880c300ce1bcc37e87150ea6519427e8e79273e027424a4187a8fe16840dc859300d60fc40a28a1f0d0e1a242048e031ec600c403386f30df21c54397852b28ce15f427e8e8701be4e7c9fe809d1d4a3fe40c3843904cd290e342868b148551fe36586c50b4a101c36586c50b4a287ca3f84d1290310347a5547f8d961b142d2859300d60fc40a28a1f0a561cbc37c840d1e96380c01e8066a8fb1b2c362947b83722cde2c085a894af49941a54a43966e1a143448d430206290a50fca57143d51e602387e2a8d31a1c34487e2943f51a43438689143e51d4a3bc60f1aa9287e34386890d16147450f868b251a040c51054758d12333aa39c6850d123582a36c6650cd606b40d5850096931a1ca368521136e51b43048b48a8df146429089ae969314844dd4a57a8ca0f7c342946f1b821a1c345946d28e62d240818a56a8e751b4345936702062972a37d4690c1251b4a37868714b151c627e85a8a8df1a1c3458103169951b634386891aaa18246ad546b8cca19ac0988501035a05a2a34c68514c61a14344868b1ac2040c5ab5465a8ca519e3458b3502062902a32c6891a81518e2908996a8c304044e149858d961b1425281bd0b5923d6344868b124223d40818984a8bf1a1434490d31b05486e062921aa8bb1a8c18f4397872e14f421b545b823a150aa2cc261069d21ae00d886aa8af0304938545581f238629e5c5570786138a923d2470055120e24193caa8a706c41a553ef85ba0bfa025c4bb05da060c025478d8d121aec9f744298abe40fa1d4c38708521e341d45451975a0e2c009544f89723864271805114e5513625c8e04a89720cc2a9944980a2138a3ced13b09661e72a23c275017a44aaa22c75f0581510e07380eb0a894f6603d82b527b151061538216a87f02ec032543d856a09aaa1dc47307d950e62ab84ea9ecf3d9c2d254379d1a063c7095185806e09d48c2911ea86b0094089543380460f3aa18c0e3024950be9bf8112a85b14bc0c3542b88e212a22edd1cd0bb550a620391a294e703945395427814a02cc254530f88e24c3aa12c6db27cd508600c9420a84706c40c24fd380e601c47e9521b853e) (q (ReplayFast.packedGroup 6 0xa6474d519d81de4e3a8cbc1d30542084a8c4d19300c945ae2769342a1ff3834705846508ce3f047e38943283942ee20287971f6a3ab423385951e2540ae27e8fc6a02308b47db500f84823eda7fbc211232601a279bc39121cd3a3e1c78e8e9e4700cc790c0c300c93c4e06284949d3709bc160447b88f60e5a746c1a91f6937d603990fe9a97112c9874a958a8244ca452c5e7099622923a7cead1f6914f689981a7033e3f1c2a08fb2899700040068a94877717940d6847f0c0217cc7dc8fc9053602042658c2f016e3f0c0678f7f080617ec7e083bb0a7917ee03a846525110eee2f98fc91f86033c7bf84030c023ee42f281ad1c1a382c2fd8fb107760c447df944123262ff22fdc3d907be02042fd85e51a960c34a2091a90de601a40328145005a04f407893928a7b11fc0d685f31f92020426580b7019e3dfc3008fb9053619bc27e8cac899718047dc829b0bca0ad47dd807303aa43dc3e3874f24521d4c3af84cb0e123f0c23282c11f8209bc3378fb709fa09046568f7e899706b423f83f107be163c2c985a11f86119424b8fc1090710e4950415b812e068c7d884fd035e05140ad80691efd0eee1c48fb1265618047dc85f31f9202042418fbd053617942258fc3018a068c1c5847b07763ecc2a08436877718047dc838b035a11ec7068e0b09960eec99544cb9f6232b407183111efe510402380cf08161d2c1f3806d224213b40a2812487772e8c2fd838b00fa0eec1db83df1a964e4c078853d0995352e0a18f7d01de17fa656cfb11d62465a649c4950b2a3f12629cfb50aee30de076819f1f651f7e155846907ce0fa427684fd0bca3f1c7e286d3034e19342bc873f0fbd2fee27684fd1f8e12b423786d3034e46e20bccfd9249205e25fcc40923392d165a2897192e2474c29485231311240647988f70a3224025f3c9b914b6356462993cf1b212e066448c0319364f3c50c4b7f8a42149c6a54b6997b632b41ae8c5296bf2d7c5c0836f17f52d7e1b4836316d5250e27b84fb03c524ce43b938512d121de43b8942926330049cc4911a1a22f6a483cb7f06de2fe2473c14b029a3fda46ec3570691234e28c8afb0a32040c50748c9990e285c0818b00918f241c48848bf90d2264a221c1391e8110ee21d902b08863f0a21dc44708763f02400c0c3100222aa45bc71723ee1eea458c05307a522be024811a8f530134343868907161ea2455c43b28292296154928891170a8c41f4883809a51a2152c2a51d3521f60dc85a890ef24c44994869a49e4b1c4ee4867896a37d4299458d86c60da45b441198b1a046405b485b81e60612423c0d327c520e61b48b5e905b2ed4616835d191120ae61b8bbf06ba324a414c4b925ad02060408f16904f2f9c0b44081909a181c04082010bc60ee44114081914e0204303860d27ca234a412c2032301208e455863911ad205640a85070a3222da40ac8af0a1a22c2409c4b30a0e1352408c07d00f601e41a683510d9e1a042a4454b80ee01ec789454790fa4052192c3bd1cd239da15ec55707864f1a0e5c3bd150507262a98e208103020447141198d7602bc055807d00f2151a040c877015e02ac03e8023003e005c01080790c0e02047fa83ef082a1afc363854b057a072419e81188393270441c41198c0e008c04080af07de105436c86bf0a961b2443b8337065e01ec055801f258a01dc7908017003e045440a81cb0156028c0e488130232211c4088829105a209499e882281030cf4057802301020f9c34d88770156007c3038827103612e435c93410d8e513c192813a904f020419d88770156028c0e480af095a0cdc00b801f022a028c03688151f0a404c20188a6852301dc03d86c90525072e05580a3039201ec807408186760cdc04041199e46072c4414081914a0f7c34d80af00ee008c00f80170232206c38886c70d924624746833d0226139471084eb0cfa48dc118807700f60084148941101020cbc0e5c86910ce21e208cc33d114a0f7c43b80ab0146072c00b801f0232205403e882b10b60b6c41388bf111520ae00b801f0232205442d82ff0eda1ce44638827902220ac4148f37104d231e03e8f230326404431883451115216e03e882310b622fe7918631202122b6116828e914b181c45280af00461b243d648a58046005c03c931e90ef02bc011860711c6503c1f3916b07dd21a643b88a510d121de433835d10ed219e1b1836910cd220e44e825311b9211e4418253117d21161769126908301ec03c82ed069d20f605680a305a920ee1378fbc902720f442288131076210499e884690a33edc2e68fbe8a9702bc055807d00f2152ca0386b90d8e151a2a5c07d00f219cc2a5854d0a9120e632788c88103227446388ad10a2020441c48c991a622ac03e88e71192235c85d88c2a31302bc0568654a26f1b1c20a4ff980f601e41ab834c9c8f01ec03c83551c8d3b0e72a8a8508b93afe2ab83c3226e385265ac027098e32d4a1185429d1b07941db84bd250939f61ab8e6b04c24c9a735c02b03064c7a71ac3c92449384e14980cb011d37662dd81fb1c2933261ad81fd051903ee16f80fb05fd2e0e5c187aa96431a14344868b154f2d5ca308d60830f0fdc0c342e1a24e0b82521c6091375287e9b38b4c93b7030c0608f3092eb4ac430248f581be049a0ebc1d103ae0bf210ac1d10429) (ReplayFast.packedGroup 6 0x3ee407887470492179487b4249831202847de82af1f72016461b80ed1f6601c426480f11efa44a411f8fc3055a3eec1a280ef06a202d401383ef07d244e42068fc71f921b4c2f38c5681e303b47d9818901423ef41568fbb068a0abc7dc81d5186e02d426480dd004e47dc8d3825b02fa18cc29784371f8102860508fb9045e3dfc02a80ed1f6606243ed8c37016a029c03884c9004e01841108f7d07de0dc409786eb01e20de40e18fb481e31f6c92740a18fb630dc0c480b501da3ecc038802704923f1c23780f11efe3cdc2f285e701420fa279bc7db2036403a078cc3701da3ecc03884c9031202d407880ef004e38347058e9507e24474771d2491f913a56944927f1d2a179401a8fc914fe3efa124c7db0992009c00c802500c23b8c234846d1efa3f0c7e085e509fa22249ff8f3704920fc47df8f7f1f922ff488086f30df646a43758749042e0b04308830d04da170c0a0833504193b8e3ed8569186e03b47d980710992062405a802709fa0fbc1f385e507e24a22746ce0b1c1a03bc07885fe83130624240818901e203bc7068e0b0bfe195c0c442a19dc60a823dcc4fd0541062600f806103121d5e05c823f016e11cc7e141899f9603b47d9819f0f723ee402c807109923a347be8b6f0e7e062427680ed1f66067c013801f00c213f47e38fc50da61ed42bc852f0a623f0c7e08a85094244d20c4c0ed1f6601c4264819f0f723ee402c8f7d0e26062401391971f8e1d5c2f38fc9283a0fac1248fc108123f0c298919f1f7d465e0138a809efb03bc076846f08da3f1c7e0913928393a362f28fcb0eaf03b47d9819f0f723ee402c80ef099200941328fbb03aa0d143ab825b0c663f046fa80ef01da009c00f806108c611bc23484331f8e3f0c250913911111d5e03884c901ba1d5c8fb91b3225205f4236852f10a344cc7e0426584d6400c13247b9863203c407780251c1a382c11486038bfa180c34144c989921ee47e5829f10a11ee624084c9052e4982264c2971f720aa47e586551f720aa42408fca887701542ca8467047e01847068e0b23d21e4c37b879727d21ee421d81451d6210e403e839108f244d4297857309da0fbc74681410bde006426493929d1b01542ca823f00c247a42b986f709de4fa47d88145027909262068888839f16fc2f28643005200940308e0d1c1608fc0e78fb1028604ec7be83e50d420f7c0a281e703be078c9b98fbb1f6e3ee41248f7f1d1a465a0e7c5e5039e08747dc41cf8346008403081cf00e601d47dd8fc1055a11e48dac0b721bb03547da4e8da3521bcc93841cf855211a411f81cf0f8d123e234846d1f8648cc7e042ab88d20aac8f4443b847e12147e0843b08ca123a5f8c2b124690dd618891b528810afe00e806c847f030c2b4406180c215a2117c0451f69018615f90dd045e3ee418880611d1a3ed2030c71d230e08bc7dc831100c23f240cd905f17e203047db823f1f7901861178fb91f6a06ac0d48fb11f660c4486e8e8d06ea1c748908005230e1be403085e528813f568ca80689d2b0aa4452486f9d623dfa41dc403244908be74d90dd10a208bc3edc0c10ad33ed40228f7e845f08bc15fcfd51f6108be11b829d1efe08bc37d86eb242a3f1c37b80550fb608b47db9265012a1c544378fcb1f6a15a441d82be8ad3066c0d581a91d1a3ec47d98e9506ca0d74092807102fa15a48f452658de608bc74d524f853e0b0a117d24f1f9208d41178fbd28ae3eda927c851018201a4924c4051f891f6e11687da80c3018403380c307fa3f0c91bd0ef1f7d1f6e7db87db10a13a360d581a91f621c647d947db846e3dfc019830d01820c647d887db1d194896233927ea42b06b47da50dd9d623f560d58fb49d3708dc7bf486f846e21bc0388e8d9d1a3eca437cf7f0556066c7da8231047208b40d68fbd1f923edc7e380c1006611bc3698fd524fe1d341fe84030c9a3efc4378fc290a308c47de483b84de43747dd477b89de3f12150c48107dd02862088fc8808b08dc7e280a11f86103c02240a1a42a48dc7dc824b1f92020406784810ef63eec15081d5107602dc05081ad03523ec47e38fb309de0c449379224907748dc7dc824b1f920ac47de80c5048207541508fbf1f6e214401f826f1d361d763ae81f4808b3ee491b877b1f7607541258fc9242a033c0b3804500da3edc428801d005a3fb42f290f70e8e1c6c0fa8245107548de91b921582ce011c0679214a46f092c7e48fb91f963efc7e283f9048244067db885124592e761f883fd07d20e247df477b8902033c03d82b5016e028415381ad03523ec47e383111d2a1dec38e9187222e403a3bdcb9d1f8916461598fbb00e60abc7de82b71f96015c14b80b501620314234871322521dec8d386490c9a18cc3698fc11f8e164429785411f663a541a2817c8fbf3f2c23480c50bca0a5c05a84ed07be1f7c7d880570346408c7dc82b31f763bcc3a686490c9a18cc3698fc11f8e440489950238346015c188902323d24874914800f0431408e005800d20451f7e1f187dea2030f8c8e984ed09fa15f47d8932b0bca15047d992491f7a3f140398297014e10e491b91011f85492614b82af1f7207541889224a46f067402b80c524861bb42928ee6a44b08648cc8fd8a3a73f2c053846908de11b47e18fc71f820f7c899857d22011b9623686e4a373)))) (q (q (ReplayFast.packedGroup 6 0x15dc1dd42a580c24f6210cc5f50ca506d61c48bf8824f091c7e440f181021f6c7de823f1f86018402d8bdd00073dfc3ed8fbd055e3ee41588fcb0bce0ab47dd90f70e961cfc92b8fb50006057404bc06300c204f409d84ed09fa0c347e386d31fc21ed40da83410a5e03c2001cfb11d621f6c7de82af1f720c441588fcb0bce0ab47dd90f723521bcc3a59121047e3f0c04b8375024613b4001806707e20ff48d18fbe824b015486586511f763edc03982a3006645da078c7cd1f65028603094011f761bec37586f30f12015404080b725620adc7de8fcb0fb611b46ca924f06da0a9204ec30d18a5026e0318021002e008c0408fc90be610347fa406381423ec402b84c91c1a382c03181270bca026c2478fb90c023f2c04e8fb300e2067407883710dd61d341188fbd249e0da432640f1824e123c7dc8221003e01843ab409d81e603d4301409b8ad2028475880f10136027423181270bca02847d884c901ba009c03483f107ce13b4092912125f23ee42fc8ee281e3118c03180a11f6203c47e184651f820e5c21b40f1804e118c06e809d01423ec43798715024a13b41f3806300c23f142778fc704323ef407884a50b1d03c637d86eb0136118c093806300c2123c7dc860128023f2c7dd924f06ba03c2247c06301420eee1888fb0843302847d8801f00c2191a093c0a11f620374013812707de0fa427683bb1f86103c7bf8eb10432027404d8125232a123a10cc3bb1f86049c03180a11f62007c03082191f7a191e06c92b1086f0c447dc4219804e049c1f483bb1f86103c7bf80a11f621f6c0d18218877702847d881a3004e049c1f780a1045e3dfc758823f07d20fc42768fb101ba09267ea81248433009c09383e907e20fbc27680a11f62132406e8219024a3a44890800127f108660508eb0824f02847d884c901ba118c23f847908e63f1c7e08fc3034a01d411f812706e63a42093c0a11f6211fc3bd8fc680c702847d884c901ba018c231847f08f211cc7e38fc11f86069403a823f0ef64872031c56900c63ef43ed8027086e0fa42f283e7014213247e28eb1024e448437c92f91f7217e44258fc880c7018c7e18027086e0fa41f3801f00c2092406c8bdd17e2474a031c027086e0fa42f283e70142132411f8fc5045e3dfc32381271d6210047de871d22420eec8c386f91f72018c00282188c8f009c21b83e71f8a028409391211d62100437c86e4886f02841f8843722421be41178f7f0c8e3ee41dd8fbd1d621b963ed80688cb3500c7e4448f881a101c7588fc924d23efa1cbc0a1004a11a42338fcb1f8e3a841788a95072e03da1ddc06104920abc24783ba8c8f08bc7bf843722421be438e918707e2132432486471f7a026c124464787e2132432380648c934fec323c0050421049e0508fb101ba13b47588126886f02847d880dd0346048c1b9c22f10dd09260508fb100ae132406e802706e60ac415782ad1f963ee47dd81a300e609248f4823f1f8610dc2068fc90bce3f3c8c3840f0e3a3dfc7588be4886f0f9c1f484ed0bca3de48cc8fce86e7007c03091b481e303c47de8373084708c47dc43bba4c23f2a1b9c0a11f62068c039805709920c441b9846308fe12045b78fc71f96495c7f0437381423ec418881d501e23ef40d1807300ae132406e8027003e018412487550ef247a412d83770c8e3f2c15891b481e302847d881a300e6015c26480dd004e0eec7e080f11f720c4421182490ef247a41b9846508d60de47da8fc30fde3f1a211c46308fe12047798fc7086e3f2a078c0f11f6603d407980a11f62068c02b80251c1a382c3018423016a118c23f848104523bcc7e38fcb061a10de1348fe08847382c70680f11f6603cc07a860307763f040398027004a0fbc1f4843709da0fc423684231f960c3475043bb81e23ecc07a80f300e6009c0128e0d1c1611e41dd8fb90c060fbc1f4843709da0fc4211830d1d423f2c2378a951f8d108e0508fb10346132406e8f790e2e1c7489091f704d21be41bb8fb5008a3dfc211870504b5108e32386591f950eee23c80f11f6602847d881a300e6015c26480dd004e0c44124877923d20ddc54a80931f8e1d2c2b891211ef109268e1922902561fe47e740f181423ec40d180dd01e205f4297885101ba02847d881a301e205f426480730a5e19241248fb906220d0c7e381d5004e0eec1f784ed243a3f642118750877717943728fcb07763ed2324c47f08f23f1c2988fc0849301cc26480a11f62068c02b816b04922dbc8908ef30e9a009c01282a11f9610dc2f291331f8218cc324443781423ec40d18057099247a437b802707d20fc411b822d1efe2db47db42a1856e18040c442498142009c012846304923a8430082f117320fba124cfcb08da2142078c0a11f62068c03980570992009c39691b30dee470c5b7846301e23ee412482b71f9611a47e182a107d243bc875840d1f7e3dfc5fe8fc885430adc7e584691f86118c050802723a6439c1f38f7f07e23ac4034424988c602847d88027003e009403080b7031218047e584690e9d062611483ef061a13b47ec40f18e5a48a40ea80ed86220842050c4c901ba009c0768fb300e2062461b80a11f960ac415a82b71f7a3eec7dc87db068a016407887b91f8e0a847e08fe508d64682078c0a11d1a3f2a050c18901423ef415682af1f76) (ReplayFast.packedGroup 6 0x3ef2002c22f090a018c030813d00060aec0ae80da80070034001847f024d000e006800303463ec2001c09b008a3f0c00180a11f720a6c1178f7f00c601840a1813d061a051404e86f32352084410b80050bca50744028fc1039e3efa04ec09b008a3f0c1178f7f00061f6c04980691f7e0fc4939409b801a068c0d38254801b01147e1809b000602847dc829b045e3dfc3ed8063013a3efc01a83f7012649fc379800d2352084418683111f6215dc7da409d81e23eec03d80451f86026c00180a11f720a6c1178f7f0fb601540308389013a47a403a8fc108f202dc15a8fcb02b617943ef84cb07e219ba0adc0751f8211e40508fb914fe23442f38fc8813b03c47dd807b008a3f0c0018061013a056c1f480b707ce0ad43ef415b813a11e47e0807502b60fac2f2823e82b713b400180a11f720a6c3ed822f1efe015404d84791f8201d4389876308fe3f1c0228fc309023f2c36985791f8903c60228fc30136000c0508fb9053608bc7bf87db00aa01cc0ea8df51de647a42f287590e9a1bdc0498fbf0712027472a8fed1f823f2c319921b04b60d8c325409d845e3dfc00180a11f720fc41cb4093806a0fdc79040458136000c0508fb9053608bc7bf87db00aa018423980f1008a020405b82b51f7601cc04991e91bea1bdc2f28bfd246d024e078847300c2011404080b7056a3eec0508fb9042a069c0cf809d07e23f1c7d98fb50126464c0ad40f1831208540788fc100ea08fc00180a11f720a6c3ed80f11f8201d41178f7f01363f2c2398e95044e3f242f282a51f8908fe04d800301423ee414d822f1efe1f6c02a806300c21f1c0db8005061a0c448bb823f1f61089e0c480f11f8201d47e5809b000602847dc829b045e3dfc3ed80550bce085440b8d95036e0da43ad924e842b069c7e387091f6906260788fc100ea3f2c239809b000602847dc829b045e3dfc3ed83f1081a0e5c74a8fc90ebe1f742f3924f06da1932078cfcb0136000c0508fb9053608bc7bf87db01e2507472a83f1081a3f2418e88a509fa049e0d38fc681e302840018fcb08e6026c7dc829b045e3dfc3ed85e501e20fc4265853d1d2903c605080031f96026c7dc829b045e3dfc3ed866f09da408c7d884fd1f8a3f1c0d380f11f92101445240f18cde026c00187db01423ee414d84ed20463ec427c839108e608bc7bf8e0d1c16447407892f90e7e2fea078c06300c2051418b813a8137000c0508fb9053608bc7bf87db063a08bc7bf800301423ee403180611c1a382c078813b027a0c3427c84fd1f8a3f1c233846f08d63f0c7e58fc1008a026c1c891c5080a0ad47dd809323521bcc9fd8bfd005a3efc99c92d521dd03c60ae8fb4813b068c04e8fb0814308e40788127000608547e182b31f761f6c1178f7f1f92100c15782211f6e395405040f1824e0adc7e58003042a3f0c23482b31f7601cc14b80ad0fb608bc7bf806300c20fc41578fb703b203c47e481891f8e04942f283df044e050c7d881a30b2106261178f7f00aa018c0d3883b0f2600b43cb818881e308bc7bf85f901e204947e342af8066019437d86eb2371085609382b31f760adc7e580030fb608bc7bf82391f9208b47db87e1237218cc3af8fc10dee352c5fe8fbe81430764001822f1efe049c14b80b5015a018c7e080a117fa3efc0298129871200aa093c1271f86018423980b7004602047e485f9081a2a12093c0030576018411c8fc9010204a405b40039f7a000c09341cf87ee2002078c4091f7e3f141f8822f1efe069c21d401183a200cc79081f50e861bea001c4230006020403085e700223f2a04bc21500664622001c3bb1f9602041178f7f00c2073c7dc80f124da02dc7dd800321ee1d2c8d492570e7e1bcc04b822f24923dfa0e7c41307763f2c0408061039e4ac211fc1450275073e23182af0102018c0308bdd08fe0f847e18fc7047e00b488d8225039d08fe1178f7f055e02040308bdd1f86100c11f8f210dfa1d4c649441388460eec7e58081045e0184078926d016e3eec00190f70e9646a492b873f0de608bc7bf8b9d045e3dfc04bc069028a025c75840f1855202041178f7f00c202d40788bdd08fe11e47e18fc71f82100c0d385fa81e308bc0788f7e8777020403080118562004212ad02b1f610626015838907223efc7e083f5115504a67de87db090211e47e58fc1025207640f08fb71d523eea094c4791f8211fc7e384811f961f6c03181a71d36100c02a8075053e118c921927f1d6a00b41c4911a824b08c47e2840108fe01540308e0d1c163ef409483ef09fa250c7d88eb10dca1bcc37b871504aa06247d98079024a02da12ac23f05660adc7dd8fcb034601cc155412987123efc01a83911f823f142008800824b0eec0318061024a051411e8eb0824b018c0928fb104aa3ed2092c6f30e2a02a47068e0b03460494186831b062a45ac09441258172029c092822921fe1d3a1ddd011006602e4032439785361f6c03180610dee48a40348649028a3ac4186813a863b3ec40d18cac854b0fec7df847314fd08661ca85e0808b3f240938fbd1f6a3f143ed8477054a01147dd86f3072e3ee415b8218808b01147bf80d708ee018c0308e0d1c160eec0348065028a3ac40168035006615dc09e8fbf1f6e0c7418b84130bb2444c4a643bb87f63efc2f98a7e872f018c8d48093061a)) (q (ReplayFast.packedGroup 6 0x1f1262bccad18ae1b241eac69d07a9315e31c835718b232d431c843906b2315c66accb706c6372a62bc3591aba146462b857d1942332e1b18dac996b32d466586391aba4adc5304ccb8c723712663c39b024d32d631c835b16a52da652c8b4d1aaa4adc6dc4b5f96be2da2656c35906ae18f4649cc4f19520d8c6dd4c5789821b3c950854297834ebc2be8bc098a74a2c52c4c378cfe19d433d868103ce47eca1e860497f71dec7624bf9830a1522079c0f303152fc625b856b09e12f968fa8d7e977f1a543478bbe97bb35ac6cf477b820e043401546978aa61dea2f5c6970bd503b615380ec8dab1a6436a48298d1220a25cec42f19692e66060806896f7100c791409386b6024a5aac55726a92abe017943e88e311c472d4a9b8a9e378a54ac06f1fa528de25c944a93ab1aec9f54761819a1d824c8c6892355198e2a984ea88d311a433146f18d261bc24b7c699228505260a492b292db15449ca47438e86264240cc555103125362dc930292530bbc97548ab87124eaa452ccd519d215946714877a2324e7a437c66f23461172428c04f22a9212e089811700a2398a423c19d286120ee0b2884686e3015c0d18370871701341c5844f079d205e05e90e48a83150488a4801856a374a3fcc5530dae16923f2c555093e0ee422c47e1871246b2157c121055d12be257910e8fbf201420c47dd8a361662112c22503d50e5e31283968fb70eb427147cd87721f1e312920e8f7f18942bc47b984021ed670a867d27951e66935806314d11e5e34390de8f2715546ed47898c3a10523c1c5530b491deea268833097215be2b78e768ddf03fc37788128ef30d64166929a8ec73d9c25485a48eb3432c1a447578206064a3a8cdc10c8a37123a7c551085e0ecc22f447788ee12b22f5c5b50c8a17aa3a6cc89020628623a5c01d11111d0e3a1851126ed1d0e3a185150a42331a3a1c96d0a0e25ba39fc32d0646045a2b7c5a50ade16a2389c5b725ad1c1616d830083ab07548b446e580a21f9232cc25126ea1faa329c68f2825054602b805502a11946643833112b9193629191568c97332c29089728c8f4d3c66783a11a19182e07e8101141117ee11f85c1228a006c08945f58d0e489c7aa45918db61b5c19f45798772178a0c2c185031606c42a1456995fa0f9a29ec01b004a045227fc0a716a913e61848ea289971b6c7ad44c983aa28dc3dd44a581d649da24ac63d0c7236da247d45b110d118e6f382090bc110ee1ad82092711023e0648049011d10de57e83ea88472d945bd44138b321efc29943e18abe3bdc29a43bb9ad636ba001c0030776183c3068db08777182c6dc4399873243e21cbd3df25b6379c1d7932486e70d6c9c6830a863b0f148c1431b8d8e118215cc0fd0f050abe358814f0e4a1ff2152c6c90d9e51ea12dc68f1b3909561ad8e36847f009c00e8112847b03fc08089d4845f08bc07f810113b108be51c80fd1655089e1138a3101fa2c8a113c0ff0202274a108d18d042214842938d3c80fb01f415b8a9a842f227c4944211a31a08446ba4215893e0732108d18d0a36350a103cd170c7a363a0f0c55f1ae507662ad8d84839f362c9a58d9c836f270c0db9351131106de28c91ea831331645308b5327a637120adc2d927a1050e25c93ca824f040c8b184da824b1a2c9ed4123876e50e2078c6711c01028e25b9356813b18ec557409b873638fa049c20702220c2a031c2012301018623381a70f25011622792f0801f21dc499836906de2512005c0df000b0c4415c400399ea3b3468140019f6a000c06a8fbd053a001400180b9045e3dfc0008fb51d5a002c1178f7f08ce11a47e38fcb0c020492006c2e728150006001800d000602e41178f7f00aa00147d881a3000247a491491c30f261bcc05480451f7e01847dc8311036e03b42f2800f1ef213b44024061800a3ec40d1822f1efe015400180b900021e4c37980451f7e018401680331f6e076400180a300c604a2030c0051f62068c1178f7f00aa000c05c80010f261bcc0228fbf1f6a02747564045800608bc7bf80930e9d00060028003017208bc7bf800100170c747dc40018006002c7da8ead045e3dfc0398fbb000202e486585e504723f2420180650de61bec3c486eb0c020b0c7e5864d06d221ca005c0611f72011404d8fbf00c601cc7dd81e100ea3f0400193a31f6e002c18680051f62068c05c822f1efe3ac4050409d845e3dfc00180b90152027403240a182464654938409b80060034022800b000a3ec40d180030e9e0aec18680051f62000c05c822f1efe12141fb80db01361c54091814501421bec37e86eb0ea63c4c161859306f2071a050c22f01263dfa04dc22f1efe1bcc0494045800a3ec40d18003017208bc7bf80550f261bcc022809b01263efa04dc0051f62068c1178f7f000602e405480a300c6383470583150636026c7db803324fe02762018658813707647474061800a3ec40d18003017208bc7bf905f06e6001600190dd1f8a08bc7bf8005080201160308fc2800b001427e8fc71f8a08bc7bf8fbd008a3ee400180b9072e1e640308fc308ce165424a40618006035c7da404580c6018411e8fbd000a000c053822f1efe3834705813309f213fc27e8fc503c63f1c1148ea10bca17e47e58fc908de0a7c85d87890da61932002c0030e9e000c002800da1ba) (q (ReplayFast.packedGroup 6 0x25a40b780b90b4215fc2768117047e12e473b8a37022644c406e80e9083a0664147876d0ede1c943ff8153029e00bc44d90d110ca318a44dc57f09da2dd409586a51eae0c7c89085fd0df20fa41f88064851f0d5c8a5830316ea07b4352831f23f60a3a20ec0fd12d205bc44c889b0e6e1ccc3b587230f5e0bfc9f7914b0606054c0a78661025600cc299871708361b8c885841d184125a60c987370e661dac3d79158824f16842bf8127193625a4431c17501fa283a093c863022e26b4817800127ae352409384490736073468c4863946e20cc089913101d2218a432c69d281e304c3414863906603e425c8e7705b60d749eb8bc90d4a0c7ca0184151b3e096c436468d82f2036c276835b06ae0d6436786cd0d861a342ac85810afe45fc5818b3d10ca24bc5788863279e05d4597905d146e20cc27f85a12316044c07c91311dae41b405c80dd06ba459481d90690e660a741b087af243a119429b468d82f2036c1ad835706b21b3c36186c90b52182c0d5890b22122c0c59e892f15e24f3c5978f5713a105e61ad835706b205e44ee89cd06c6273a305cf671b9105e61ab80db149616048bf86c90d861b34367835906b61a3447f84ed181e045c30589f913ee2d840bc84b509aa047c9524c0f8afe12e473b8a37106603e408980e909721b3436186c909f61a0c609841513fe0b6c1b1930d142d292e36486c30d9a1b3c1ac835706b6036c34688ff145616947b385a9231606ac5ce84ed022e05e4305c363141a28243058a2c82f327c45b08ffd20120da40bc468d9496280c16d8c0f0afe2c7c51d84b91cee28dc41980f902260bfc074876f0ffe1a343418c13082a299c86886b110da27bc3488a5f07be3a24511860f14b5304e2f78a7e8d1b1a3434e86af14cd303e2d28f670b52070c0d58b1f14762e7625c90f11ced2c7e4348a2c938f271c63193cf1b3d2bd659e93cf125d28b68b1885692cf1fdc5168c99190e2a349e78966945b1fdc3478a2d12be25744a28ae5896a040c9e64a2d81fa21649318bf28fef28345048a17139e1fdc4774a2b8d9e1b3436186c91ece16a40d4918a941f4fdc10f4a0786d20d8c56849d1a74e2bc24d6c0fd117d1ef63b587bc910f078c8a847bd9192087c58045f59826021a1bac1a306e916ae9468b5687ab0d8c1ae89ee828f281428b8a0e8233405c0a3904281b70f5419785ab0afa0d5c06d8c5706b60d6408c87bd18fa221c2fa8c710a3231ca443cc0f0a3230523decc7d15ea221c3de8c71163e303a443cc730bea30523decaf525721ef242dc521276117d658f8ae4823304642d5857d06ae036c1ad83590f9a27422c1cdab0a36358208cc5ab0b0615f41ab83d501b6130436793c506b60d6408c83310266216c4438391135a19fc21985f513a34744649863714c2357497a8da8935b395409986a50982352a42dc5850d4a130436686c310b62bf46a5939a831326ac31b89ac82330d6c1ea85ab0afa036c62b8119065e06223dec9f5140e27445168a2b05b634820c4cb451a1904661ac85ab0afa071c1ad80db022e0d5c1ea84c10d9e4f1436686c3173a36bc0318929065e2d1408c818907a24ce4015845f232244e20c4c32f00c60d6c1ab86cf00322fe48be85470896477c0c4411987aa36bc11184c10d9a1b0c03186cf06ae2e742d5857d0b0a160c08c80db278a0a2c02080890116093425683d126721ef46b64daf8d9e0d5c5ce85ab0b060fa26cac3a3024d3486347836310da303c08189f49a2318dc69a4b1f86c6348451692b91a212bd657a8ae595ca0d8c58f4d4b8d9a1b0c301c603063d34364c08b1d045e34349318d368b570f5426083570d9e39cc2d58f409a7b18dc62c4d3ba7aa1d5a699c10312b934ae08188ee996b188c9034bed940630b495c8c6296c32d844fb810111d92d8608180fd12950f561ab835907aa2d845bb8bfe975330a44ff810315d92dde1b48c6096c30f541ac8b6106de32e25b0c35d07ab0d6c56e835906ae315c06d8d2b16c21b245bb8b6313be4ae41ea8b7296ef0d641ab8c5701b634ac5b086c916ee2ed44f792b907aa2fb25bbc35906c62e125b0ccb517522ddc1b18b60996b1b3c3648bcf173a2f0c2be85a5093e32d2695c3591781309e61393f513f92f065e08c75a4f2371a5e0cbc123f91c768f3871c97830da4247cbd70c6e2f8a06dc4c10d9e0d5c3648c751382036c70c8415091e187472a40db98ea036c82c47c58c6e26f206dcc7509820d5c367848f01b60cb435289c106b6212ca278e5501d2113e111831e889726f412ec637136d036e63a842d0d9e0d5c5ce89c109824f141ad83590d920cfc70c8d3d09c62f04a27848f02ca058c0fb844f08961f142c2811901b60a3c12e80b6995b022c08941899b8a371c347818898eb352c72580f90d9234ec20a8cad18ae0d5c1ac8c7d18ea305c31b8c1a98eb315c6ca83591a5631d41b18d289a57087c3b787ff18ae18dc69983df1a5536561ad91cf1631352e65683570d9e4b7c260848f17f250842744d3b995a0d5c36784c109c6392c247840925bd31f660f8c7d06c634ea656c4c10d9e0d5c0e58e63076a0f0c6568e189a870a6c0e8944701d9046616382cf023134f626093c519eb1dec70c4cad99ea123a62bcc571c9613041ab86cf091e32b462b84390396138c1da8cf5a65632d62608e730b56) (ReplayFast.packedGroup 6 0x428c82581a1023901f600286cf0d9200542d481450b26036c276826d00fa10c4142828b033e0574041812701d2427c08e9048824f4244822811d8a6211ac88c884681d3051427681d30f761d5437b91c328ae211c0b38f8c81074274847904d03a622dc423407d800a1b24367801510fa16a47b3808300f9038e0fb81ff0055020e05e829d033e001436486cf002a21f42d48f67028a164c06d84ed02ba059c23980e301d2020c899904d1f4a45b484b40e9a0a23eb4879909881c70aeca0088ac810701c4298846b0ae63b9c02a8f8c80fb0a740a284ed1fde058c0ae816700023f347c188470182448477386f908d611bc2b68fe71fe601f47ef4015810616840388091000a051406d835b002a01540718fdd202a10c4142828b051222bc3b0908120f641d483e80dd20fe074c0198e9328ad038e02d80f909fa05a205cc3d50172286200ac5a1000a051427680152242211c0744015800a168404180e3002a03a67c9815f2081005607080830b4201c400280db00ae03a47ee843105161d848409075002a41fa074cfdd01f2047c0b48285051608dc83a81d303a24252071c14501b613b407488472242038c08e81651f060a141458f9903a63e5a08ec001050a0a2c81281d32039038e07480e300ae01c408e8165202904767c1843105161d847d28f97002a3e7a041c00504da020a074c0e902b205947c640e99ffa057c7c340838b4213b403f816b028a03a4423904102be05647c98547010503a603f816b028a1c5c074870102ca0914120854720fa05dc83a4091800a0d6c1ab86cf04da513c0b686c90d2e16844198a37012102e61b789e081231b3436180b9012103a689086f913ce3e4a05cc107097213ec877838901724d640c78081211102e6083814501d21dec0f181e7017103a6010807b05ee0c5405cd04120f6132483c4091823a4172002c0db06b60d6436786cd0d861b241368005146e20cc089823f004a007c07280e901ce024481d80b902e2417205cc05702da28dc25c85a50b5a41b42c0857f09fe3c6c6c98ed70172033c7eb90691f1e0a740d1802f083a41ac7f48439138246bc83885ff07d10246002883306b628dc08980e901ca05b406d86cf0d861b24136809102e216942bf812714fe063e2f78828824f0d64136835b01b60014419809109fe1b243678127146e044c07281710b4a15fc2c08d93033e009411f801f1e36033c76b807101d212e42c9818f044e10d410b418f817213b4742841b033e01c40c78feb1f9a3e0c7f88fe314fa015c20190fc831f063c04f8c3d051e10fc3d587070ea6124a147c29d2149085e8518fa5217242cc02a8468831f067c10b8465209e3e9c860819d08da063a113c6cd0d8617fc32b421780e2063c7d38f8d087e015c376418f80e2015401791e9083a470c82790a51fb20da48bc4171a1da2e72048c833146e044c07480e5003e05b425c86cf0d9a1b0c36485a90b5a160487480910ec213ec877937f0b6e1f8421c849b052e41048408f931fba015c0ce828f1e1900160b884fd000905e611389870206248a002c35701b605c42c0917f0afe0d6c08b812702f213b41ac86cf0d9a1b0c364826d000a16b48c580b9019e032406a821720123ff4813818f053a4084188871d1fb1085e10b8363054203f469942a195f224649e78af6842f0ae45b08916831f1b3436190091ffa409c8178f870002067c02b829d005e1074816818f235e1eac81a87032386250c1c882a0831f10e42238fe9205100161ab80db22fe0d6c08b90ed0a8e01dc218828505161d8406680b7000a0adc80a905d210241ec84583450c660ae44a94005a02a417403880e12082420483a907f20f2015c1c3803b000905c61ac8357024e28ac36486cf0b4a16a427f860b016606ac136835b01b605e40b884451216045c007830d0d4a0c7c9308575218e40c40c78fef08620a1485a909f0c66085a2bac0db09da1b4c81a9055031e037c47a8ff30e2e10c414291a7217242841a28fe4888b242c83786d3001e41c43529261063d05c608b8171201203f407f82b906c62bda0b8c6cf0d9216a430581ab0336045c276817102ea0d8c1b78af916fa0cbc4b3417185723ff40b880e317ee05f41b493b8857303f407f8ae682e31114818412782f2164c06d84ed06b60d5c1ac86cf0d861b243468127145616942d4860b033606ac485910902e203f45ce8117170240247fe90310572310c222c531226640b215cc35d02ea3f6438f857482e326a44ac89331eae2c7c4c9416d897239da093c4450d9e1b2409385ad06ae036c2c0917f0d1a05e4276835b06b24174038817502e205b464d89a901fa405410f81170eda12e473b8a37289e1c948748761022641040a990811fba03a405d828f05720a741ae921c888b1b3c36481270b5a036c1ab858122fe1a340bc835b04da256462180fd20ba40540b78117097239dc51b90e901221d8408990811f263f7407480bb005e0a3c222889d113230840bd829709350a3e36686c308da422c2ff90ee824f036c1ab85810ab21a340bc835b06b21b3c36686c30d9209b42d0918b0172033c06480d5024e22644ac8c4301fa25a40b7828f106640bc7c38001204e30b4017829d10ce1076224846502f50a3e0bc80db06ae1b2436186cd0d9e0d641ad868d0b02462c06480d5024e310c2ac895901fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c0ba8519096a0f8457040f38d4a03cc8bf92670166352c1f444438c722c6221fc01728650a161a382850a6e157c644441d883a0ae41ac843f020604044f0832d11dd10fe1558359190a107620e80f905721b3c70c81031762107407c86cf1c32040c07e832d131d10d630b906088633d846ae441d81060d8c53243d580c6314a1c8c60f0c1a29340318a4e810703e43678e1901050d161ab835b15d90c567288af085731b3c07c8e1906ae0d6c15c8ba8860303e44f88ae3020638645f942b9800a0d641ae80f906b61b3c15c8e1911a6321215cc0db06b20d7434a835b05720c0450689cf096a4a648ae86af03da17242d787f51422094473885e08603040c57f42b986b20d7464282ab8d9e5152113ca1515fe03f44b2412785320b02002c127000a0d74002835716ee049a08ec36918c50246577809114010016093835b000a036c08e835716e104761b18bc913de2b840ba8a0f01f220cc08e41738b02110a064c6391639001619680c90d4a049c00280db06b60d6436786c9065e0aac15c830102e6169430580b30272110c4859109063e130c9de82390446177414583e882e715640b9890314761484533417382e626a44c98227125d05ce0b985211b3e0a245ad4173965e05cc6a4430186b60bde43488bf147603f459742b981920d8c09342ab86c62d6441980f9043e29943b68739054b45946ce42a3803e044a064c32f01910a5e62c8639183903261ab8891065a0322147c027003a046a0decde70341032636786c9019216b4352835b037a12e451b883302da513c11f93391a9643ba12bcc510c6e316a0dec357000a09b415140c986b20a5c3f7800501b60d6c1ab826d051e06f40648257054730a44aa852122210a8609b80f684af15fc35286cf0d8612e451b883302da513c11f81a124ea4ce48858d4b04ae307431e8c4e851f0a3c1ac9208839b022c0e64297851e0d6436786c9065a182a147c6a50d9e1b242c081390b4a3d044859109098a130c18f80e30472088c2ee8a850517127c8db41a19eae0e2499c41778c7a31ea093c17703420d641ab80db106603e45ff821f0eda049c50a427f84b6458212bc6710972072c6f380e5277d06861ad835915fd05de1ac8c8502ee1b3c36485a90b4a0d6c1ac86cd0d86095c30581ab1216442413f828b093e0682145c33f0d4a4cc418f8223150909fe34e940f15fa103430e8a8484af0cf41ac835706b6036c0028c9704da09fc12b828b151a2c0446491650e6e1dac9ee428b8a3a2fbc579828982ea040c69d427f82ee1b3c36485a9245e057436486cf0b4a44240d0c40d080e44f48db4177800a036c1ad835706b21b24136855902ee06844af8c7f0a42147c64c8217a68e31a20d0c1a117e62bdc504895d02ea03f44b441a18d9206844778a190a3e1fdc9a38a0483431b240d089450a42147c54681d3a68e2fba0d0c4b503a505de1ac8cb906b2036c64b81770ab20d6410b8661096a28240ba827f0a6e0d640d08331190e05dc2ac8285068e1dd4407903f0c56320a142c631190509fe1ad835915ee06841988c8702ee15643db878b0eea20346eb903f0c5a320a10bc17706b60684198855906b2085c6438af714121a3c16d81750a6a1ecc3db87a30eea375c3178c82842f05dc1ad83590ab2085a12bca170a3a281210bca1503a72bfc0ba82168343036c1ab855906b60d640d0833d03a5089e0ba84b5265e087a0e9c35706b60d641368177142a0dbc5be81d316f1085e29a81031c221eca0e9c4b502ea14d43d987b70ed61cec3ba836f26e2375c5c382db0206065c151868f06021e8c01b825683432e2450c8c031606326c644874d096a05d429a92190f65063e5ae93f515c505de1ab835917fd05ce0ba8968824f1ce48b28c96817308048db40158ca22c0464c88c91459001600a832d000902460818c2a81070d6c1ab8ba8802b001436786c9002a16b40de85a50afe15641ab80db054a45fc0a284ed06b60d641368083281e058c0ae81671066024405c812720123e1c7fe902f00e2067c02a80c3108e470c89082ab0df240d4a4185f314fe40a2093c12706d205c656889df02062d8a093caf11406040c61640b981720d8c1ae811d95c227bc0818bb48173402405c836306ba05d45e44091812201f41b789e115a62df45728b7881d3014c2ec87e6812345fc5f989f110f22b8c5fb8103016e40247c38ffd205e219c14b817302de3a72041c6c90d9e16b42d28559010603a44f88b5d15c62a3460182d90d2a0242074cb7106d22bc46318a0305b21a5443680f901d1020e041835d01060d8c5e48ae113de05d44b4816301d3040c419882c8107020c5c48b8713c22b4c34782db012321b407c810310664e0a041c16310660dbc03ecc9b160632243a68a2c802b0d5c06d8005054a45fc00a905d002a00141ab80db054a45fc03e827f20ce0a8c1448a951fae051427683590fde058c0ae816720de402481d8c451f1e1e5402b91330176470c041906a80fb00141ab80db054a45fc00a807d20d1020e23591e880fb13b40a2905d02c605740b3900920763e3c74b91950f29005600286cf0d9200542d4815d00fa001436486cf002a21f47b3816b012205142c980db09da0d6c622913301060b1c23981450b2613b405b8017003e020408d8247218a40cc82990b70a6211ac43b4083a14e) (ReplayFast.packedGroup 6 0x145c03eccc724b500560048359196e1b2436186cd0d9e0d641ab835b010600540c58c84802b00141ac80f506ae1b2400a851700fa1a7435c81d30512189c0a3407d899a002400280db06b60d641368a8d142e05d408e914f0f7a1eca00ac0f50012036c1ad835706b209b400a807d151a05d450b407d84da0d641ab835b01ea1b3c03e833d248a28b203ec4ed0602215c3d282510e4e1f0403e8945267a087a03ec331031d005626684ed0d9e01f439087c102ee0c3410f814506620054546421f862a1e9439d876f248a087c18189f1068e251218acf2d1a56215a0bbc4cd031e0b6c5168f3d02ee23220c7c9f10602063c12bcf3310ad05de081833d11dd01f626682510f3e215c55b807d060103d6041800501b60d6c1ab83590d9e1b3436186c902ee062c07a8af715f2273c57d8ae304ae0cf448c40f58d921b0c36686cf06ae0d6c04181770316001406d80f515da2d0c59d8b2b062a095c495431586620d7456e418b882a062c18a42578a364f3a0c5c3310d3a2a0c0c5941f04ad0c5670c8a83031608fc12bc4092735062e34e84b9062905de1ad800916ad020e1ad800902ee0d5c0418359031506c60d8917e83172bbc580836316b504766518cba81070d640048177196e00240bb8357083a020c048c11d16e5020e06d835702ee002420e8c4101060014624889707aa0244361818b12ae318c12b876d0e721e3c0cc8e51220a14942248c0b1382307a12bc4b905fe0b5c7448256883b002406d81770556020c04893d687c34f5c6c643d58122001400480db02ee020c1ab841d07a90ea625a8857229e366426c85170aba18c422085cf007e0ea21eac3d51892310461589570a360f843e08e51138d107604880050012036c0bb808306ae0f546248bed065a4e021f0c4b50ed20944181885709b2145c1cd85cf1816220462843d5843e1db439c819302ea0aae1b18d9e812300240bb808306b60d5c08182ab01220e461b18d64870338646a84315a89e1402142c35d1755020e0048a63065e020a0c5c6cf0d9a1b0c25c89290629020e364835906ae0024041817714020d744f641778d921e22041c789142d002614281770316002404183e10a460e441c042a589720a921c8c60d0c1e0e441ac8cae87230d640318ca886c3457c10f42a589c60d7ca26428582ee036c041818b00120a141b0821f0ede1ffc3b687390c9a0a92142c18b010600240bb8005050a0e449118a54850b062c0418009043e1dbc3ff817707e2148c32686b122ce0f5452f41778316002404180db0d9e05dc142841d088a111e0e58344888b0d8c511441d843e1db439c836322ca33a436781cb1382081a142c18b010600240bb821f0eda1ce41f080db083a4594142441d8106062c1f092b514710a1695a83631a9105de1f0818b01060d6414292b518de32140c580830012036c4e0821f0eda1ce41ac81771422459464a428581b60d641f0818b0012020c3678285039631ba142d2b5043e1d9c90b87af05b631fc504817505090f860028359194200241b0c0051995068688f91c923d900261ab8005188e0d841ab81a10106062c0048519185100261ab9263001227da1b0c1a106ae062c0418359256a2fca1afc38927350d1e0a9814f032606642ce80c300663f6422485f483430d641ab81a117fd0c5625c8e190ef60e2427141a181b60d5c0c580830d9e068418a852313e627040e589f50c7a27f218ac31513f10d164e091b6862b0c54436868f14050c5632e86af0ffa1e3c7288a028343062c04181a10013002415cc37b19661e0411ec65d203d00261ab823d00124a443478c6080130a742e582b90d5e197417f876d0e721e3c0c981991b9e16642ce819f08ce112440b800923090ae63fa87fd0e6a1da43c7819927de09ee2ce8449230908f614e835704da1ac494787f50ffa1cd43c78193033216642ce819f006e02f42338449111a05ea0d0c523047a1b3c1ab85270a4606844a389c10396252431e8950847b0d5c367887b1382072c13d41a189721b3c2718e1906ae1b3436181a1047a20e4606423d8d9e0d5c4e081cb189e0d5c31e8c1c8317020c00280db06b60d5c1ac86cf0d9a1b0c11e818b15d62b8c57482b915ce12e470c84e310aa0684568836915e10ae628c8deb0629062e1ad80051686036c1ad8359057208f407a835b06b2020c0c541a1821a12e435281a1071219fc443877a831705d48b287370e661cec39c87a10f5e1f243c2818b068a2bdc1a3855f16050d1e2cc85370b36148c21e9352868b05d41b1837b06ba0d841af83470ab216642918344868f0f84a268ae0868b14dc2cd8075087a1194062885d107d08f61ad835906ae08f448b891906c624ba11ec345000a0d6c1ac823d15f60d8c5a3423d81ea036c1ad8359010608f415ccaf906c62cf211ec52702ea459439b87330e761d1439187af242e1f2435786b102a2054c2cc859d0cb6197420180c30ac2157429c834700ea10f444540f381e640020c5c51910ad03d61ad8357139a0d6422240f3831603d401380f2810708f41ad841d0556020c1ac83e115ed08f61ad8005083a0aac15c823d01b6020c3548359125a111c48c88eb06c62bd2223c41d06b6020c1ac80ff088b273c1b189dc847b2c9411e892485730cb415c43e186c62cba15cc41d05720d6c4e582ab15aa036c56b800515b2)) (q (ReplayFast.packedGroup 6 0x35cc28a89ae8bff149c286899a864318dc6bf427b8d5209ec19085ff000636ec196865b0aa62a0c70c8a37075a18bc34b802506c6313c2e092e68d2f0c8c089465b936e3554290865a8bff0c84352827b010217fc67b822307c60cb44db85291b760c9c654865b0d1212e451b816d06c64ce462792f30d1b04dc18f465b8d520c8c5b445ff87be0c866dd8d79065a26dc28a865b14b217fc65483211b1e21d434987a717e10c864db85150d2629643778d550642392c5a6884b27a6039c34645ff8a2a1a4c86b86ef06c61fcc6aa8c4f0f4e17fc5f88d8e8bff1aa400180811cca398c725912f00a20eb473e85fe8cb70c9c32d468d957a313a32dc32d136e32a452c8d7921ae1ff439285150d4636ec1b18c4f05da088c18f8323023e2d3407e814e8caf04240154651a19e2fea326c5150a0e262a0d7c2ed063e06bc80146318a9a1aec3448e651c96212c0738aa526fd0ae60d7831e84f7368c191863114b209ec6d8869105da2d34193832d195226dc29380fd19661abc94882770fea2afc39a92bb200509ee13d8323169909ee11182ed064e0cb465489b70a4e03f415c945d023e053c39087270e6a1da43e4819927de09ec1814631864e324a317c3271951185e2b2850d100d17fe3208abe8beb29646aa92b9169917be16c920c8adf12e42a9856f106502f62be80bc8b3722942af856b19ad132629084c88b2b18dc68045858a8e33da2c0c4b1157515fe25c9358831b0b1c0c642b7814e0adc036824c8aeb06ac0a041c3815202cc0e145739622246c28a8b088adb33e44b9851519b115864bb852719dd14f610e900685a714f418542cb85a60b2a2aec08b0525151e31b8cfc8a7333dc31f8a928197032c16a44a381f2003203eccd1094633e201bc07d006d14de03b88af0056433c29ac3b127e114c604781130fd2045a050c0c10141145e8ce813c855f145415744fb84120a52264c10110b11116222830a88fb11f4185449381fa458223ec6811d8911ae2a78e3a889346a437993fa888f475c320883e888b1a0427444418a2a455a219ccb30182054a210c3c30aae450220ec621077a1ae43638e6c882703fc40943e18d124dfc26f885087ab4bbc6e2407980f2487a1d4c6c50d9616921c8c3a920b20e421d4d06107a10e4683083ce87034e6c70243478d262efa108d331248d06de10881b686871dec2734315946a2982180c5ad035a1692155c4df22190a26294851113350a1666a8c5e84af434c6d58d830a063582124cda31af215946dd421f829609220cfc1a3033e40da10bc5071999074e23e8432831f01ec8e5418b818240e45fe4177814a02cc256416fa5ca36920a3c55f0ab6338208ec6890fa503d69cd910881e742142ca908881b7161473940bd89821402048c22f11fe040c495408381b212b203ec4ed263633c4287897880bb1d446e54037a636267466f85251ae9005673b84eb1bf2002625f8112800b01f40048a63000a002406d807d01ea0d5c00a8c490d9e00dc1f080f9070100de1448d8c802b036c03e80091b3601f40048357002a05d462f401581ea005408184cd0012036c03e83570eae1cdc399876b0f421ebc90b8037156e2fb438283a91bad00de9ee8c40802b00dc1ab800900fa00541c88c2a806f0054004807d006e01741b1939680bb00dc00a800901b601f407a86cf065a01744d3945527ad017643182aa806f036c1ab807d0012310400a80f509da1b3c136808312ae017433082d905ba0b7c01b85250122302a01bc0fd023a0c0c01b81470f0900de07e811d0606224c44a837b053a03cc3e087c30e6a1c8c0c98199029e05bc05e80371fb248741a187170826108437141478e4a1ce43c78346823b1db43c780f39ca2318a02ec0fd11260bfc3b687690e4a1ce43c78781032606641bd816f017a0a740488c0b0a4a49342cc81530aba01740bd409183962704628863d183d020e367835700fa002400a80830122111c152407d802a03d4041800501b60d6c1ab83590d9e1b3436186c9031601f408e8147067a071c08b80f3065e05dc4318b6306d230b20bbc117038e146c8fc40f38d920cf49a38177031e040c0e98947126a05d407941d3896a145c26a87a50e7645944aa418f867a263a0bbc2d902ee0d744a54177896a040c14482ff128e49643b64147823a01f436486c30d9a1b3c1ab835b0106062c00a80f5067a051c0bb835d11d905de16c8f3d06ba27da0a3ca3911fe3cf416d832f13bd047600a80db06ae04744fc835d065e278a08ec6c90d861b34367835706b6020c0c5801501b60474611832f0509047600a86c906ae036c9a3811d180a0d741978b8e823b0d6c36486c30d9a1b3c1ab808303160cf408b80f5020601f41ac8005038e145c80a407d81b6001436486c30d9a1b3c1ab835b0106062c07a811d148a351461c934719c601f419e89a080fb147c6ca807d1b11047636486c30d9a1b3c0c5811d067a27ec6128103129e4d1c1978c0726f2147c12b82fe823b1a74364811d1466051c35c833d11ee28b428f86271439051e19e9212823b05d41448a0f01fa0cf44c44015800a0d6465080db06b203d4041800906b60d5c36786cd0d861b2400a8c99141a2fdc0c58c7f023a325410b85171b29047600a80db06b21b2436186cd0d9e0d5c1ad8083001232640c58c7f17ee283407a933718d2) (q (ReplayFast.packedGroup 6 0xd0e04d81af0c0e1a941c083bd1c5a178c89e867f06861dd49de4381813606bc3038381137618344bb4381a7660e021b5c09b035e181c2db87c3095e4ecc9da409b864606bc3f0809b06d62d443068b0f16a6159430cc3b9019115965a987c70991145e5a984c98c7629c21b5c6070b6e0dac257c607044627540409311065a1eea1b5c78527690ade3208d38813712bc15b809b0fc2356c6b188b31a8218341938c8506d628e2257d32901350ade04d81450fc24db417c81af0d0e020430385b7044618644ea84810caa145c16b931105da0adc26484af21ad026e40787e1035e159404d8d5b0c1a333c42384308137026c6c28e0f14c9026e3ce809b0c0e06bc423860d153a08041968816908f50743f2409b8c1a337404d8cfc901b18e4661409b835e181c31d809b15251e766be81af0c0e1e8c04dc2010136178a2b2c80f0fc215946a78d631aba49444064565901e06bc303879d0aca0cb430687ff0402205a3cecdc31b8e18346828f6b0c721f3469c45658fc2434c9b681af0c0e35f46d385650f4608042f1839b0f39203e3f081af0d0e16dc111861913aa0cb428b89c505da0c9c4aa836312c9203630b8d408fc306bc3f0880d0f86211c306884b101e0c8c3c0484b86462c3a423c32316a1203e35280810f7a0e5c09b80bc901b06bc40782011019203e0d7832d0f86181c2f1839b101e183442588170a42211a425c691102e1abc3fa8251207a211e66788398af210c240bc9bd12ee18e42bc8980901f356c99489ba901b0cb44068bd10a421ffa3f0c1af0fc243340d7832d0fc208043f7880d97a24b243ffc9bd0c76243a3f0c32d0fde0c8c0d786070fc215e43ff87818f022c723ffc7e1035e181c2bc832d0862498c08087f7930218e44de47efa8de353c293898e8fd32c745a9841f16751f860d7832d0f8602043f0867d0b721e2c6f386530646181c2f186a9168a193c02887e912ee333c5878d0519fa040492990348fd318346d38b511ab61f9e95c8a5c8fc306bc30392070f861e8c30687d399fa18ec54947c38d0e16dc1f189d5270e1f0a329c20503f200aa15bc2b114de194c15b47c38102181c8c092db040a00aa3ded1330fc91eee2db86a30d0e145c30247b78c0e178a3d7c5b90b76195a3d1cdbf0c762b1228bc6a3250e145ca2e47a18b6e3d123b3c6570875196e3b3860727661a1c040913d0cfa19dc338865a8f2b28f4519478b8d4a4f023c2c38922791e0631c8b52870312e41c0477581ca044c02787668687181c9d98081227a19f42dd83428ecf020430385e30bba0f246f34765878639a49e54761876644f23aac0810c0e1d462f183b31bf919362dc80f489e31934a318d3e88cf270468d44338c7225fa1b6d145270d0dae86b836d06d61ff439287f30f4e145434880fd27a2054c21992910cc200cc93f857109e1111e29386af0ffa1e3c2cc859d1966119c06281a7053a111a3a6c9ab0a32262a2a6c54d0da105be0b78d888e73336c67645498976153c5fc80e70a911cce34486830d821392391c6890d7612ec34145bd8102181c302867d0b7e16f420383428e3f1b4c015471d8d12433c9c94717877e106402184ea8e0f0e6c89d47058a861b2c34146578222195a381c5570dda139427183b10ef51bb62ab84bd219e1dec1e284ea8da7512427246978a42147448d465b90a213a2329c0531e09165630785948c632c4c3078b4e8c5f334c3078d588b5726e4307897a89e7266431b8996895f07b456d427b88e615a20d7c6a904f606bc25780030c121aa42798609065a26ec994865a89e7356c4e086ec895f06bc13d83df0c1e151a220c6371ab906be193827b035e196c13d81af0c1232bc6be832d1376435c3fe87250a2a4db4307870714b906be0d786d3064e06bc13d86a9088213cc28a832d035e088c35184af0b560c8c31885c721ae2cec57687f305da1c122e3caff06c62d622d5c32d035e1a5c31744f3865a06bc191892a88830c8c2d541af864e18bc17c82230d4612bc13d860f08823374196899b01fa13cc2908d410c6235a49eb8c350c7e06bc55944f393364db432944418c5e09ec9b6860f065a13cc6828c6f12ee110428a871689e70cb42798515089513ce13d84af0c5e0cb417c86a326da1c0c31884f30ca62592279c62f04f612bc9b6860f221e1fd43f987fd0ed21c942e384f30e0f03f438344f384461a8c4aa89a505da13cc4e247038c1e0cb49b687031c1e443c4c787178ffa03f43928707a52232cc0a981f103de0a74a0b462f948212bc13d832d18a623fc86b87f50fe61da4317832313b118be47f85150d26088c35182f90c5e28e431885c7149227fc17684f314c91c162798b588b8f21642c085c68e072594642862f89660404349910f0fea094431792908b8f0b8c2e386e68ddb18f4896465b86464d9a329c0fd0dd912be13d832d0bfe196c2578d73064e1a4c4d7860f1942435c3fe8cb30e4a0a741918b4301fa4a440a981f103de505a257c27b065a196c257899b0ca61b4e1918b348ca703f42e586531b0912be193827b065a17fc3698323095e15945ac46d38d26183c17c86d3044e1bb62e592908da71a4c8878cb3095e1ff42b1878f0b3a0a7431f863d0ec91a5e1918b2b0dde24aa264cd41166a266c2648c348cb7299419685ff14a629042b284ae8c5f173426b45ff8bfe) (ReplayFast.packedGroup 6 0x1ffa3fbc09b265225023edc4d90136219c29087f689b317d41a185b301c6181c6fc87db10f213645308865077228d243cc6070686038c6fc85b31ab618246aa83b90861136616c839b0686040c9fa92c10eda1dfc26c84b510f20ee40df887b23f921f631b8dbe90f70da463a4879a54212645e18d170c72365a3edc6070686038c6fc809b0b662f8c42583b91ee116ce1a185b324d621522e2c507147d16ce04d83430fb628e44f58a6114b216cc2e283df1481171628384b30b8921de1ef821690eb148422547db86860f7c3ed88470c6e35747078d7e837f1b6c0df88188fb71aa43ed8b68842f085c6a08521133521b61dc8df890ab018c54e45f58686038c2fa885510da2704935941d227d21b62fa834310aa0ef4434c775068521562fa83430c0e215443490cd0af121a642a878090c705ac0ca48558bea0d0c42a87cd10c5215643484310a322152434c09b10cf203486a843102060c52406cba70c722f8a2fad1d101c60d0c2fa91b713820edc433809b0fb62032433c3430c0e37e42ff486594ba182452c486381362192425c09b17ae18245ef40e39096218c303876510960d0c43186070af2127c071809b219a21964328d5d25ee36a2432c8650c762722432cbd125f618ec081851921aa29e2431c0e3153916f62de8bb09097038c976480d901a212a42ecbb70a2a24ea42ccbbd0a2a250242acd1f0c7236a2425cb4d17ae43548db80f902451f6e04d87da901b368c2868d788beb20342fa86371aba14646d448479aaa141c6bc47e79686146459545bda57227aa0fbc6930d2a2eda071c0e30b7a0d0c24f81f7076e270430387e703ca12f43f647e780d606ea0fbc3430f9a20340fb87e70c1217d2421c3bd0f8d203e25e8e768b7b038c1a191b721de1f1a24cc4310a0e0a2e68a86391afd038e14583430f46038c0ddc3b70aae07940918e65097a12fc656928481c71264040812303ca041c25e80e30ce602043bd821d200e06ec2de453d84c214f2145c06306860a2c1a183df00c6434c406c09b0d5247445b487db8b9618dc94c8be28f47018c8db47558536505a30bc5cd24590bd627287db0ef505be6b3816e83ef185c3048b3f0a322c9a0bfc01b03ee4fb209ac357004e0064993931f04be05fc05b40f785ea131409a817f01ed0dae348836a8e9b356429089b88c2f2d04594459596fe1d32169c2e905a50d0e35480810c0e16541a180030c2e203434a880f25d2481c87a83350cfe16e41cd897704aa03e432b8ccf0a42456a30bc5950d52000c1a1809b0102181c3068bdf0f464ba490390f5066a19fc2dc839b1376095429490d101f2195c3fa90651ab50dae349869517710d0e2ca860706860dac2c287550402185c2f147558fa60dae2ca860d0c1e36c41a186070f4608042f183c30ac90d0e2ca8607101e210c2c28343199e080490385e3073628842ca880d05b2161441085070a4225dc1b5875519ba04be097864c9087203c2ca809b0c0e183c3068db116a22f7c6ad820105b214742f1839b14ba208608192c0901f1f4c3d1c60d0b2a1e8a406c09b172d1f9e6ad87e71b4d18c631c8b048b2b165403186308f7718e45c546318c6216122a4c5491c951e763ce8a8f0c722a423cec63b0c823302318c60f0b2a1e74294806301362f5c31887bb1b751e762ca80630c1e026c3ce87e199522f5c3dbc3691b75165654e86070b2a4bb42db93ba8f4314a429189ae891b0ed417486568913148c86887fd0f1e1a541b2836719661674246848923ad1e7604d8bd70d2a0ce44db8333169a056c52c457f8d1215fa32dc4b90aae14d467a45958b2a018c32d8bd08e97045c000465b8cb614743e9465b8cb607b42ca809b219a4a649838be28cb71e842ca464b89a62cea318c339136d18be3a5806c8b574adc52c45958b2a1e742d5809b17ae0ccc3dd45b18c1e36ea2d5c7b70b6218bc31885ab0cb6026c3258bda8cb7026c3078b9b0c971a5416c88428b631edc32d85b10c95196e34787b701361e7432d47c3873e34923dbc7b70b2b16546dd47b78f3a0ce43db87bb86d232a23dbc09b17ad17d62fa8da28f3b183c2c2464b8c961e16294851d1315196e5a68bd71aaa26dc16c88208cab02a416a46538056379c998461787860dae1b585659a5a36fa0fcc4c50f1506be1de855325fd026e0d7809b0c2e0ef419281f9077a159230bc1f9013606bc303832306861f0c9d993b6895f171c5764343961e18345a8432584061eda0fcc343035e026c0fc8653077a1f1c303936d028a2a742bc8421064a07b407c85ff25210d0e04d81af06860f0c257836b8c1a19521a1c65303f2026c0d783430c1a33f466e8d050c8a145430b880719de15642b5855319ca11aca21865a8687194c9b681f906d606bc3038cfb0a520d0a329c09b035e194c1de89c10eeb1f1c54e4653895e18343298cfc8cab203467e4653813606bc0a1880c895f07e41b5809b035e36fc67d8529095e07e41b58dc30d1e06bc303834394ba03f496c41f986d60be404d81af0102181c1a181f9077a08144e289bd1376266c3228617135e39dc2f184bd070312fc3294205877a01ac70487ec83f30be41b5834306d64d941c0860d1a0a33f43228cdd013606bc04087b7040a07e486786171cee33ba1c0c36b013606bc6df8381095f0f0c696438186d606bc3db82010f45)))) (q (q (ReplayFast.packedGroup 6 0x364a175c2a705d63dc424783558c4a080c2bc43258dde27aa175c32505d618e431b863b12fa265c3e6890885d70c94169800706aa350434c8625040615e454e90d10fea094478487c705d60e6c383d34904a91a6634a92ed06b607f427aca4101fe038a1aac32521a21fd43b48355269a2cd21aac325000e3502192d0d10fea094400382a7064a263c225862509e90c961538115064a1bbc52e82d3064a1bbc1ae82a706aa0c9425982a721a21fd4128801520c6193416b8203061603e4474435586aa27fa326c2d30b6718dc3db44f58e0e43d2192c2a7000e4764312832485a72e1435482d3022a0cfa169cc91000e4c5c00a86ab0fe61e9c3fd877d05a625744b184b3061f16d483185ed061e13d2169c007262e005435587f30f4e048427a8c84855f414c0a081ab2111001e00382d3091e001c15782d38d520ef43e387af067d0abe97686a9002a0b4c00385b3055e0cfa222cb33147e20744cb42afa3ca07f41ad836b23ea18dc15788f90c7225fc2ab83b7088a03e407142af86ba0abc07c800d189d16ce32685b3000d19360fe86990c99204631b8c8c8fef12c42724007800e0a9a3d1c63918c91e5670a82bd0f45001e00387950f5f080c4268a9d1c2a1e8e3d78ebe8f2b001c97646a78c6e24ea003c6a9000e0cfa155cbe3137a056c5304007978208042e1826d05a61aa43b08007038e1ed425382aa81270d6c78e84630bc219fc04942aba0ea420c11c824b20f23e4c00883f726ca41fa003c2010ec23c2434485530d4e1e541da83c90ba610ec9c6872305561a0c12580068f2b0d6c78e8463022211123b0cf0927664ba42f183c90ecd1d0e1f583938726138a34cc63710f632c2326c015136a329c6bb835d189a128c15744478c4a111a175c62505d504d600f81348c4316dc326438d8d322fc20c3c3f1030d03c631080f085570e3415546a18b721d82149c4bd16a904b63618295025a0a4a324c29b288d002e02c800a88773c2421d415b8d2a056a2fac29b0c91061e20181868a7b204473544639e12118a26fcff91cf90b4e08a82a78d520cfa10ec93b01fa2792055c07b003e02ac40d92c483e71e5428c850d145d07ae0f585210a3a256a0f5c95d0a52319a08ac3350229049604491e0822b137c0fe81eb0f4607cc00683330646018c35482a7022a155410e83df1689045635082e70d7a0d6c34581250dba0b4c08a84a5803a022c0289284822b0454212c0e706950b4e35e84c10afa4ebc34193a522110a9e1ad82170be907ae26f87a303fa07cc00682e71c8e0d6c78e81110a7a46940f585350cad084e1b48ba483e70ccc0f9861f09be07f41ad80630d161e8c2a58213048e109414a82d304d6022c05a82a70e860c2c08a84a5004e2eb488e474387c64e322aec08b09e70a5414982c704d50a9e3548743064607f410ec35b0be9084e26f87a3043a155c1ad81fd1e3a152c34582130126205c9f5857e843b137c1ad81fd06461e8c2a58063002a084c18580f9089647f4433848e84271a0418287f683e70ccc0f983df09be08740f987a303fa0d6c2a5887904260c2c191941900c6085c43a421387b215720f9c21d09be1e8c03181fd10f2152c27983e310da161413682f90bca005441c909b212642c40e882a7007e07cc8c782128abb0d6c3458c370aba4e32436c35b0d160f440458051052630dc18544f38d521d0c0fe832300c6161427988750032009ca0d8372843b0ccc26f886d0f4621e42a5855706b607f403185851e3a1a2c10e844502220c148d28881097227549ac4881a7e219cc9ad487983fa47ec1188424843b152c1ad81fd1e3a0c8c03183b1078a4e34015821d09e627544c844f3827e21d4294851109e521d600a905321360c445af8637247d21b619984df0d521e8c41286dd0aae049433c81e4904b0edc2ab849f1cee116425d91328f471e8c26fc82525d90f36341838f09be0f32434c6a90b2a18fc463486786d20abc6c248398a3a14a44c748178d763c0426093588fef2d541748657063a4e320f5c21d03d516ae6aa85ab16991e669af8d6e835f080454e4015835e00522efc6c90519136631c8c7a888f127c43641af866a06ba1a1cdbb0c12370a192c20310710bae33f82e905d60ebc2ef41af835e00541a18607040615e422383250629111e04d880c864b06bc3038343002a080c2bc8325088e13642908430864b0ef419244d9835e181c1a1857921a21fd4128886908620e6c5554447868600540d7860704060fc440b41afa40206bc1a184470aa646dc24f83b71cca1362223c09b091e1a543cc81af06860d142ff844b088e47746d444478d5e1ff439287f50e6a0d0c1f8815123fa373c22347db948626da0d7c1af0f330ccc00a4717824213d20d7c01501364bb4225835b03fa17d429081ae8c332ec429089408beb112c8fe9201091e1a5407180ff035f47646ae40e38d5e32cc3fa82bb0e6a4af414a401581c6005438b83430bea287c0d7811716a62d44595892b012214845ac864f0c8a40d2071c0150e2e0d0c50f8b5301c6181c30c8df88e2f0d0c38b80150f311c5e00a91d08b6746dc0dd92ec89b344cc22c40158bea0d0c26c860701c6154c38b81af002a0edc8db41eb84c207aa29ec53d219d13662d9834309b2356c3048d5517a21f3421844d989b20d0c3ed87f70122435429088750f9a) (ReplayFast.packedGroup 6 0x18f412a8da081ff00346368c9f1382154c63c81cb255d024e0038515001a323c1b48d80801b001c0068619001a024c07f817f028618e449b417f801a216400340ff801a1a9c049c00d000e186400385270a5200340498859028603fc2a981cb0f7503fe0a18639173d024e0038529001a024c13289c1013b18dc5d040938c6e2172006c093001a027431d83691225027604e809381260034003852101fe18ec1b48aac81ff001c2908093001a2a1a049c00d01261ffa04ec00d0c762412049c00d000e14542948527012602742a980ff0286072c3ce40ff800e003428a863b1565027604e8143152d024e0038529001a024c003851523e9024e29c89c11531003600380ff0376024c0c4817f06ba00340f5c83912ed0036006895482ff06ec4b24093837603fc1ad817f03120824784876108fa024c08883b50ece091c1468261001d06260dd825c82ff03fc1ad868b0d5206241048f090f2a1d8404983b5079210ec3b384e1048e1b740bf86d1015251420c4c1bb000e07ac0fe8637250606220fec9c103f907ae31b8798837703fc11381bb000e148429481eb054e003466742a786d220b2006c2091e120d6c173800d084a0e5a0f5c209000e07ac31c87bf18e1089e0038227037614841b486371ab1089e0dd80070a4232020ddc1bb000e14a407f835b044e0d7415382091e121d8412a847d012604441da8767048e0a341308c08854f001c2948585044e18e41b482a713824b2a153c22706d2001c28a86371af5089e003852901fe089c104879504aa1e8a113c0070a52161431c822713824aa2113c0070a2a20420ddc00701fe06ec4b8863910b60d5411341bb800e149c294851501fe06ec15382090f2a095431c8cbe854f0a9c1b48cf2854f119c94f41bb800e149c2948515191606ec635425584120ef404941bb93824ab207fc007002a03fc12a81bb054e247c31c86370d2e24743e68926854f1a5435687f50ed20b643e8914b03da18dc4eb82a727ea263a153c6a911e223cc21a84cf20c623ea0ddc3250c7224740dd891b0a2224840a182a6864b1a5400a86ad0fea154c16c916101f220cc2758637064a07241e1863912fa14444b543258ed21aa422285110c7215b40dd897e84ab03fc3548695000e005435687f50ed20954480898f27ea0c9212ac2550aae3d720fec637086503fe003801501fe07f4290836b06d22cba1b5c5210d2a1ab43fa8769103a0da451d41fd8a421a5457b836b141103fe07f80070a52145434a80150d52154c35687f50ed207f420988330396050c07c914b0c61104e4218573103a286a0fec695002a1ab43fa876903fa20cc07c863722962c340dd844283fb1a5435687f50ed218dc22240ff800e149c2908695002a03fc519836b164903fe00385270d2a005435687f50ed203fc0fe85570c722c5c40e8a2681ff149c07f85571a350dae16c8492864b1464492430fa19e1a04169c26111b9095612a89251662148c25c891b09c60ef4153c637124d095634a86ad0fea1da48a580f909d6386498d8637077a1e62113c5270a423532109c1fb0bc107f629385290a2a07f4585822719ad07f60e58e2125ba2cc207fc5270d2a1ab43fa876901fe386407c914b247503fe2938515253d03be1d9896c81c716dc414400781de2f8c077930701de001c00282a703fa084c5c28639128227ac9b48ba70f2a038c07f8bb08427123c077c0ef04260da46e34227a8aa452a109c0ef1961080e1098d3481df03bc10183691ed5080e08a80ef800e03bc11380150d2a1aac3fa825105a60014192830f0406481c87a867f0736095407c84db01c628e2187c6870c4a0c3c33e86770cfe16e43108255233602cc88e430f8406178418782ea864b0b4c00380ef002a1a5411386ab0fea094419290f5073628544b28aab19090c9600282030c4a321418785e1048e19fc31084fb04aa0124072894c861f152c002839b09b603e412a824709f6013498e42d381de089c2a582030f2a024c3b083c9076a1d9c1238cc904c213641ae8b76844f03bc0038227002a1a5435587f50ed20b4c00a86950d561fd43b4863b0c720c3c5384227844e005434a86ab0fea1da407780070402001419286950122452c07189d881230244117898e864b005434a80ef0d56089c00387f50ed2048431c830fa29603e47188a2901fa2602113c0150d2a1aac3fa876915fe089c8a542eb86d2358a169c63b17a21ffc9a68a7082430da45ac41158c762a2a077c5b323c9001e00380ef022a2ebc49f8bbb0dde27a208ac0ef1afe001c0778121022a0dac6ae89bd002a1aac3f987a70e2d04860778b53000e04845d79329127d048600a80ef0d621fd43b48b53000e227c8a540ef802a048408a836b0d561fd412880ef05d6001c5cb8bb1177a0b4c49e841313d50b4e2da8c5d0de1099631b8b92824303bc0038bbd176227ac1928e0f122903be13280ef02410abe2598695061d048686887f30f4e18ec3ff8717156503be153864d0406099416990d10fea094407790f50bba0e6c33f870681df43441ad82030fea0d7412886950496091c11c80ef024213d44cd41218242204c251895484cb001c00a82a71a82263c09082af0486092c123823917a203be17c826d199215e409f81411cfe03bc01280b104c915e6822904b208e3e3414d8edb01821d04a2244ff89fe)) (q (ReplayFast.packedGroup 6 0x123630789b6891319fc24685e088fb02d432a40d181a20a5216ac0b1014a0b52233c9bf0c72260a231ca891b21111640a88b51196140c45d444387ba02da21dc63f17ad10d602e90c68867160c4e144259a6e18f46dc44138c7e36e21ddcd6b07762f742ad8d8687ff18fc4db437397c21ab21b5c3b50bc10d9e3e18d5483f3009c0fc436586ca1402189c367062610141fc83ff1f390d9e189836707f60fcc7d543679f46100485643658166466a1adc6210bc10c4e189835b07ea0fdc7d7435b9f4e0ff485f4355989e36ec1b78bd684bb0d544d7403784ba00da1aac48b1301097698d825c866b155c22f43258aa63d42189d0b12152100c7cf430f80a20f420e2c0a70162071213ec27d2625020e2398082828f166c452814719e50c2e23a85a885e711fc93942af845a4bf212ec25d0a4a142c4ce425d9362144c6ba41d983a219243ea41cf83b2073a104c48b1a6d073e6b98dad0ad6073a0ecd34b03b2073a0f9c6a5026602f20cacde726723d5a0bfd3610b4d042e95f8c76820f0c0446d40ff8a5214444cb40ab9d1646949c9400781562f8c003833501564c1c055817f024203fc00a810b13d62ec456e8107172d042e7b8926b07722f8410a86ad00fe1fd44f58bb115ba2e1439a8103032e45842b3816b05ae400a083c51d256d041615e8ebf1c2a041c0868de681ff02ac00a800701fe0654090930703e61aa41ad820901f20414085846307360ee459686b10fea094426d8bb0832b02ac5e780ab15ba02ac2de817f815604849838007044e03fa090c0ab091d03fe7b880ab800e0cd409080ff01561a5400a8b5305b205fc3e886ad22c207b43fa80f91d7e1da45e893f514c105fe07f8a9c82434bb407fc007066a03fc0558695000e00545a982d90242089c0bf9160824302ac5a982d901fe1a5400a9161024205fe53081031ab904865a98db3002a1f442ab82d90d2a458407c86ad0fea17243fb87ea81ff001c19a8695002a1ab43fa876901562d4c0bf81210d2a03fc00a86ad0fea1da40558b53229603e42a98ec509d646dc1e488d7061e0d7462c4121802a02ac5a986950d5a1fd43b4812102ff05fc9fa8430824346dc055801516a61f440f686950d5a1fd43b4914b01f20abc0908e2907920ed4002817f0d2a03fc00a86ad0fea02ac5a987d103da0d7439a88fd05760a5403f819502d64c7c62c417f81562982090cd311b521a5400a86ad0ffa1e3c66d924d19f903fe65880ab800e03fc0bf80ab02420bcc0a18335002a2f4434a86ad0fea1da412e93f50991097612e89d882434bb4055c007066a005407f817f01560bcc0a182eb0242097634a86ad0fea1da49fa836914c902ae0bf80ab0c6e0972055c00701560cd434a80150d5a1fd43b491df27ea4742055c2f301fe001c18591d90aaa001425c84e50da605b405583b126320952185d1d91382155c43f80930cb505fe003833502fd0826104830b062619fc991431384123c2418583730cfe489a0bfc0ff05e600548f2814302fd0bce26c863906d234e2132c637108d07ce08781bb878650e20c4c639182d03fe0dd8007031203fc0f9826504062cac2838b3484cb03240f9c0ff03121a5400a86ad0fea1da400387d103da07cc3da8265088e07f49fa851d144109963e881ed04c907ce34a80150d5a1fd43b481f30c7210c49fa8a2883e700540c480ff03e61a5435687f50ed2452c07c81c90c720a9e1458511198507ce34a86ad0fea1da48a580f90fa207b415381f30c724fd4685850d1a0d0a9e31c82a7055f0ef488384e6854f0a9c29185111a250a9e65e850d197d09963da86a90f7e47ba0fecd410a22333a0bdc0e103a903fe07f84c9031203fc0bd8063002a07f459540ff831205ec07f80150fa207b41538bd123024adc13242a785d64adc03182658d2a1ab43f987a70ff61df452082af14b907f634a86ad0fe61e9c3fd877d166a0abc5a8417b8312001c0bd8203019105ee0c48695002a1ab43fa87690fa2452c0f680f91d7e05ec0fe85b5230215920bdc69501fe005435687f50ed2452c07c81890fa207b475f80150fa21a5435687f50ed2452c01d87f30ee20b6418987fd0f1e1cd431d8639051628a468f83670b3223f42ac85630ab60d942ce8d17018a46c40bd8862831300540c48265054e18dc5998507164d0a9e34a86ad0fea1da431b91d927ea1712132c1890c6e16aa0c4d2ed0c6e062407f91d10aa61a5400a86ad0fea1da48a580f91d8a13ac8db8f17078a0c3c12ec35d189d09561ab912701261dea0c4d2ed23a21a5407f80150d5a1fd43b4914b01f21fcc3b882d9062609b439a91b7024616148ee818923bd07f68a5858122b906266e7848881ff06ec8f2801503fa03fc031811481ff1a5435687f30f4e1fec3be87f50ed2062407f8afe844f0af46ec86ed279507f60fe811484070af41e193cb26421bb20fed1e504021ed426c41bb866a001a0c4ca0b14120abc509417f95fe1a5435687f50ed2285407fd3f51909024e17982d2801b12ec5c891b0800f001c0068093127e145429485210a4e2eec5ca8baf179a27042a98ba5039618f45ea4093801a26f400680070a42024c64183691abd024e04980070a4e14a400680ff02fe06241b48d008313154c4e081cb040618f41b48db682ff1a5400a86ad0fea1da45288ced103a27045a98d1d152e) (q (ReplayFast.packedGroup 6 0x1e366ec864d27951dee3bd878d065e2e5a3c6c3691a091e2e30e939a8ef70cec63742af8b6e185434d82ae8ecf1da412887668eeb0c8c587477184a21da429a476785fe1984967420f865a083a3b1c20b09bd1d8610581fb00551d7614d91168e831b3c92a459b80a6166a383c053077a1c1a231c3bb08f605be231816f1af51ce60a58f948e2f2a14189470783b60c8c10647058cde50ec9b284588de317cc76946ef829a279a231c16f08c505269ce88e70dde05247c546ef91ce3e121f6c9b312720da44b043058d160c1215fc3ed07d602a415f46ed8b8a0faa373c5571531042e3df810a8dab0f0c2f146a79d7e042a34cd20b06051a5e01280190419094e12988d8886b161c21a45d58426193473b422584c208922aecde70baa1572328d339005608448e682a0886b0eec21a42138b76084a326c67d1c6a433a325c23f0f2118c6728914d10ad18862a98651219e0ed427142a185e20a8230cc05d0c9e40d2263c42f098d0e061e087b507024f2a08ac115196117be52d8b4f02063562263c4c712da15449d485428bdb451c0cc45d19df62b2a2e2c23f115516ce11f82928acf0b3476041c18382509221ac64f086900260918567001116be45083cf09cd13d6337886f08bd08266d582091a05079e0f384f48a27155c28983348543131415043d1802e008c1e893c683cb170c8fe400983ca0024091458fa74a140225bc39b0ba10bd62ab86ed05e911ee0038015096d116e24f8555076e1e0c73b86630b5a11ec91e845a896f12dc2bcc5c318e912de31b832316a61ec43fa8769067212da28ccb3b16562d0c28c8e5089a70e8c26945658d2a17bc20e45378446170229ac1030606173c9514531967e26ac526881d179512de4de8a61103a2f8a20ec2ab236d00362a7800c844b16fc11243c1897a14d2078c0f1083900ee0248536801700ec005412f8b6e04ba102c62504090ebe35d870487430124298438d8a3a122a1b5d4530b1d0c2e31e8b1c857316cc4e242ab90aa042a153c6311541083e17682b90695072e18585ac8217083c08581cb07420a9a0e5c20f0396042c1d0820f05560dac3d086190c724a020e5c10b041e0aac19181cb075e0a9e15386390516144467e41cb8aa6072c152410b841e042c1de877482170e343268015041e1a1c1e085791a72159454e8d2f0d521b7435887f321b21fec3be810b096e153c6ed45798d521b7435887f321b22a742b280050f1a34e425bcd310c8a347c2148d1687830e3400a86b10ffa1e3c31c8cfd249a36a21c6c20f071a0ebe1de91071ced0e361c68d39071a0c8c155820f054a159469885b50c8a0a2c3788cc2871b192c19182ab041e193400a86b10fe61e9c15286870c7232c4145836318b20e3435e82ed0af2365a18acd710e71042e1d7810b062a0d8c60a8c190da90ebe63c836318350c561b183ae821718e408542a58aa60a9434b420f862a083c24c43af982218e46194297896e1b9a107c315064600543108297062a2a7431081eb0f8e2a74155884105da1af400a83150c4207ac00286a50d0e0f0427a82610b8a0ebc108868f0f6204dc2d787fb063e1df410785ed0ac9188619682aa862b0c8c00a84310f02122c18a429788621e042908091052e488c4e241bd879206f21b5d44d02664e6c310836a844b0bbc11246558972386436986548d2f20cc51b84b90cab08fc3c581128c9b0c9c155464b8c72371a2b0c64b1655122e0818f3923aa1aaa155c00706f20c8c2e186a9153a09b4918877900c60b3406390cb049a0ce431282ab022e122c2538b4501223e1c8179021204e4074061803303a20a6c3ae82c289170aac0038a9d2462031c16680630ef2432c126862506720d6419180150d0e124c04881eb26d21aac3fa876904a2122c8a582ff24be2ec2245cb2b10ae2cea155c007153a48c406382cd00c61de4865824d0c4a0ce419180150c9a0aac3d085608557122c19c936905563dc431c82d914524f444c0448b963a2d0c58786b1091645d2326c3590d0e0c9424993a100250a261448cdd0a2a25da324cb8313cd191e36782948c63190456746199986148c68f460b9a2e190455a45c5938a14846b141eb83d620e42908cce89271b6c24944d38a3a134a2dec50f24710e961d28ab08b6714546c245ab814a4cca293c38f03bd0cde7608527066e14646aa41df83be2d9a2d3ca790c822e9a0e2c1c50705166e02684f285770aec953458d88fe1f7a2c2c17321b50e861de91fe80fb0e8403e43cd90d60e3c2e04305860a0f3212ec25d12ed160e942804923e6023422c80a924e916063b180b30c1507f60fe85070a3a3372289d1f308b1025604a817c866f144c31f851915510c8e191833686bb0d742c689068af3395454d939b1d7a39ea2b9c3b728110cde19b83330adb001c65b8dcb06d22fa220fccff198a107c673456780a2012410a4563842e26322a6c2751599152e28f8d608a73139470c867326b9149e6d185138c7e2ae2281c007153d0d9e323836689f7358c9288d5c86bb312c652835d17a5108e415842306de2d945fa44f59c260a321d0c3a11aae0e7c1d18d2687430e841d18d0e84a7213c129889687ff0ffc48743438686372a219c7ef0865136e3ed89c2891b12344e143d58c660f5226cc9810c7a26da267cba71a720dbc60e44a38aaa3a7a249c6bb0a99) (ReplayFast.packedGroup 6 0x30c0e484470931030e86983230392005406180f9042e2d4c6bf850d0d26089c8b081ed05ae0b6c263841d188e36841e082551635085e31b82171af214348ee42178392030c07c8323002a131c0f682270c76085a113c50d0d261a645a142178516089c55940c3842e0a2495581230185085e14484c7042e080454b42898a46143466e81230515085e09181bb01870c5431b80c2839317fc15c82170a2a131c0f680150d521ec43fa87690512072407c83030a05145628c89b70a2a35e228cc6370f8a14546bf450386461222061d2e103d502fe26d832308aa03f44328a62817702ec06180bf1f0102ee7c880bb1fb513fe53a847b14f506a60e181a889d7013c075433f86460cfa264c09b0d5903ae07584ea898f1ed4155442f8dae10ba0d4c1a909fd0e061de85d4864b1a24192410ba302042a15ec2bd070112260648b56860f0c1c24444b5a26e386215dc30303da0aea224c03308921d72257c1ed01f2460435344ad8402004415544a181361ec222dc38d1a9d0c6e1b18c4682ff0edc4e0849f1cee116c18d84bb22e648f40bf442f8db20d72135c09b08aa10bc6e0810104d510be04d8d6083d307a40cc442d887210721ebc36f12a10f1e91886dc87671f44495434d81d619f47ba43298976151423592d324f90c2e193847a85a30ef42a981c9009e03aa164c309237507ce196850283071e4456f41338d0e1c4a082c3c10e3d03be1ab82950bbe022c130802a81b72a9c3a540c98a2e036c5ac80150f621fcc86c80ef167610a49808b43166a001408280c881b72d4c31580da819303bc00980c90fd2036a064c0c923a21a1c86f86db095d041620d80db96b21a3c0648aed01de2cec0828b2b13b205d46cc87b30e8a1ab41b7855c81932d4c06481050fce005435887fd0f1e03bc28c8b588193005435e8105165603bc59d84b523a21a1c4308183000e0bb4264835716b21a3c3d887f501464b441288b350ab21a9406489d9248224ac099910922662bf49c380db0ec249742b04183a3a21a1c35e83530db6437c06440efa3a2029c18582aa81b747440828b2b0a3a1f9c3f281ea814f041459580a70a3a1f9c290850703d624ac59a81bf03e6001a053c01516a615448e8868710c20ca41e384cb16862d6431d8a7103062cd4053818101b5029e21683530d0e154426580a701de10bc05b82d101121d8c14a41839e5e1ff43c7923881df0d4c12f834c814f15443438f5b0996060c25080a7016a097c16485df0ec20ecc07784c707ae12b2250c6870aa2132c29e84df085f15441d980ef085e131c3a784a10dd24c5229ec20b011648c21e3d1d106522d4c2a886870d52218400384c91bb61b741e3818120090f1e1ab82ed11ba098412f849b01de14f40e6c3c703990ca6576832915ba0dbc5ac432996b216245a1810515da005435887f513b21ff43c787350aa22cac347836315fe4b8c91c8559166a39cc19485c782d602440c9458996a62bb4264855123a21aec3438f510b8d0c2e1008a68820b1624534830b169a1624082430b861616262c491d08b774a1404692950a2516265a984c910c21e322aec09b15b9115e024927c841b045c7294029805200741064455943e2d5a228c803155d03ce079908c8563029c1588974886b103c0f5435b88e61dca166cba31cc61622135c9b70c12270a075c117022603ac27141c58646044a097ce5f1cba1b42092c0150fa1041610082aa8023041400882010f9a018c3d085e280231a1c0228201020a178c0e283c7240e19fc36a92e90f9a018c13685c30da21e5c0928f2908a2115c3a884f3025e01b400881f926c900461918117038e1d64048900b202640347c2901708060042097c201020a178c34380450da215447948797038a08a419e812e84530cb4003412f84021b540318751240e1f3409741c586b20b34361410580c617842e985b90f9a04142a893c2820b018c2f085d30b721f34135835b040208a408281c50bc216ec31187cd00c601143cb8f290aba04be09791ef08690d6e3438ddb0aa201141ab8797040208a408280630c4607142f085d30cfe1f3422a835b23dd115621a835b86b604c452b422980c617842e985b90f9a08a42aa93c28453018c2f085d30b721f34114826b8d9e4f0a114c1c50c461f340318323008a047408b8aa7168a18620e2c5e10b761f341008063008a1e8c00287971e5208a42ae81c503f2001a0e2c5bb059a1de41358339038908a610087a3000a011408e87970d0e1b442f085d30b76188c3e68063064609b42e187af240a1de422a825f04960c9c1148339022e2d140489021203a3e1c817902907ee00423d7c7a3000a080479485e10f9a018c0038247052a022c0fc8de68f47018c3e685e10b720faa2f0c7cd0402018c02286870bc2091c36187a1800a4d923ced22116ad1b0e36884570529011633b86bb0d86080490385e1002601143c3c24705290dee10084f285771e1c39d837b057606622f6c4bb0a9e0f0436984de8ba303f42f6881c8a1f143c2e8479593ae11ec553479193da040c5d9477b803650d23bac09b08f5194e5f4864188f62f5a06fc52f0b0d028606f80a08a8f1a1c32941eb94421dd43bd8d0303d61074661863d0c8233dc1008a9283d71dec6818547199e040c3c8848b03d6438c1968b968f231dec00a8d028a8f151c67b88a70fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x78e1918b1483bf040c13f41dd956a18fc6c741c58402042a0e0c1030606096c90541b182021d9a0cbc19704e609d478a41979db209c476e419589f21a24428416d8d8a1b341c187f0828f13e41848808826b005491540f586460242071caa701361e5205dd2990b4d01d628f81ea801b0804006833903e50036121800c806f0d4c1a5400d84820c2411f8a77001a01d408b8765227a398c01b85b70fda04b454e4037873216dc120871701ea00dc0a38587218a42d400a841e80eb0c2403a8116814f085c0f5407584020f0c54e400d8612045c16880bb014e0f0c00689d500e9029e18481170aa613aa006c243014e0c2408b82d10aa6013c08980e70d121c341e189d5001a440c19f858101361b241a58284801b013c1848113022e08fc168824104860f0c05d80e701c6085ca13800d2539038e184811705a207aa05dc309022e08fc16889d50e1a038c4448309022e08fc4ea804f0b6e1dec09a871d067e16440e08309022e154c344878304aa16b2053c309022e0b4405d85530ef604d402790cf0d121c3411f80a701c63a2419f88c52205029e184811705a202ec2a987650dda01d618481170aa61a24152833f1ea22a72039c11d022d01c61e185e3227a1a84194858280df01bc31b88d480df23540b6806f06f2001c03887d70e8a065a038c19502da01bc1bc800700e62344351807100ea233447285b709421fd43cf81b10d7a0bb474480a71182366429d88b301c622e2053c16d09821c8c45c883511660c8c70780a680e701d4039863511c901be0b6806f038a1ec447241c5802a05b20cbc4a111c901be451806f02da0c2c466406f86461fd43b48735064e05b4038806f10be21cc691914b03da03e41558ebf106a065c45941bd822e1a24a17416d91c205b419e881e82db05b441a88e100e201bc07e81910e6e1dac40e832f10e506c644783631145065631c88a882db0c8c42f4135802e0a8a096c12d13821f1c8db412d93820ef48db40d180564c64a2c409783ba00aa041c4b90d4a03440998083065a02ac04b8053025a19dc0de8732825b02ac068813301060cb404b86a509721a241ef8526812f2a0c71486c11eae0f7c04b40ab81560cb4041813301a21a9425c8689064e04b47ab839503bd04b619182a5038e090443840bb848215ea055c08303fe034435280ab04461a32055c0bb0156155c068832d0afe21fc0e2883281770f8c1f28bac81070cb404189c1015704cc8db4097864617ea041c3270106025c1979125083a4f2204bc12d01561794068808310660cbc18684b90d1204d436085571d16071c20e8391009a011c11184a7041202ec84190851f2241cc83b8405012d04d625c808309c904b60418133000a12e409686c109d21e1c1c58012825b001479480ab01a23d5c2f884b902660cbc041812d0afe0c740d8412d8d4a1a32055c133065e18a405584b901062282055c083097204b427486c1015504b60418133065e034409a8003025904d63528689079a3d5a096c00509721b042bd84e9008e02f2055c13301a21a9400284b90d123d5c57e8134810704cc06886a5000a12e434481950106006c00e804909e604b497386030b81020e09980d10d4a12e434481e71eae07e404181e30a6d020e0fc81e7032a001405e80ab04ce03447ab81330b8212e434485f702da020c18981ea8107020c1264267832a03440f38f5703f216fc07a41f981a2079c352868915f9079e0ca80ab0972079a055c0051e52034425c8f41071211fc9cd8bad09721a2416b80aa832b065402881bc83cf1b04271419582660cbc73181950362155c2524195826e0712099c843008a0cbc00284b9040204cc1e48a37032a377c2748049078d065619786c70aae12b49e44133800a080479480d1008a3d5c2dc84b9026607e40ca41bd86460b5c08941358b82077c00d81e681a319fc09a921101a106c620e842481a30b9417682ef05e204d48db8557278e034432d8113224904d609a82ef05e206c403b802b076219ec0de91b6836304d417882e5036220cc196811283630bbc17881b1236e0bbc176800506f506c625c89c10aae21fc082413585de0bb4002859a81a3001425c808b063a013c27940bd80820344036408981820a6c895875c804b052426c401f8d4a04dc205801f064e131428082d70542009c00c83db080e0b6c34486c50d96099c2a0845d01123f440b485ad0049022636582a1004e150422e81370d4a022409a81b1017a478c0b48149089500960e3802485b70f7c16b82a1239a007c1b6402582920ffa00fc40b05ae007c196832305e20a848e684c5026604dc1dc841d077a0cbc553864f00ba18647c48fff0296119a00fc2d7004e006400f80250d0e175c32842d7826e1a9417893bd05ae0cb41918117076e0ef420e832f08490b5e1968323022e13841788323022e195409b86a5089d0ae624681ea8517422439c904283bb07740ed88dc84cb099446242898a7e1b4c93e84e484cb11fc540861b0f5904ee132942110d604ec9c84265897238a41af850084ab0df42cf4227847e045c1f4939b09720d9209dc019003a4e2c09d4217a6ca0c4a0fec5c507cd072638b81ea818707f40e480c317ca080c14540c38a22030c0fe81eb104a46dc4118381153907f610b85071aba18dc10b850703fa09946a9421783fa09946bf41fd83fa) (ReplayFast.packedGroup 6 0x19c3438689029603b411684f9028e03941368e751cde0a6c06540ed81c205340a58e391c7a06ac07686870d0a1a24219849f084903b604d8b4907be0502070c6870d0a1a2426d88771385032e065875f0dee2e645fe814b1cf1032e06082c0806b02341f881ed00ce1b2c36686c50d0a1a24345840d0a56380c79d8f6d006a032c09793fb0de61c5407084f901ca039c7438ea502961c641d989c281c3058c76740cb819602342068f6d007a13b407c847301c23a1c0b484ef1ee616849bd40e182ba3b3a065c08d081a3db401e84ed0d0a1a242b1408d848607ac04680cb1c05023604681eb015b0ff4076408d848607ac6f880d91e9101f602980778d0e1a2420387e280cf019c056808d048a07ac03b807d090249cc0768df080ef023403b407d848a01f40468015048e380a03ec0e100ce02b4365870500f9038612386690cca0384302407d811a019c34386850d1201f2070c0ad00ce023436586870d0a1a24119822b1c0e380c6f0801501c213d403ec3cb00fa37c2070c015011a02b4033866f1be61a1c34288831f3637c46f485cd0c6636d2046c067015a1b2c334866502ee1c1404682310e55023603381eb01c20ff4056866f0d9605dc27a888308b22224013866b011a19b414088dd030a0a1c0528689003a1a2c08d83850e0a179436686c50de21804787812f1d4a05ec79240e180ce02b433786cb02ee13d444184591112009c335808d0cda0a0446e8185050e0294344801d0d16046c1c287050bca060478c8e4d1d32180407081d51df9023603380ad0cde1b2c0bb84f51106023422c418180ce1b2c056817709ea220c3378f430d0e1a147a68181046a3e6c7a583d51e31060603386cb015a05dc38286690cca1caa0bbc2470d0e1a2403383cb019607aa076c3f91bf5023603380ad285207ac04680cb8196036620283fb1e95032e7a483fd1ed9023605680671112007406c86cb1da2023427a40a5806a00cc770407b87fa0fd46fb4077848e0914701406780ce01ec366866d224e020403b83f10d0e1a141188245048e08ec7878e031e4a38cc7778f2904a609cc228827d1091019e123806680f31a24345809080cf1a1c34286890d16019c03c8ecf022e038c71e407980ce08c4342837f067e19943368259063d019e056806b00ce01e423f86cb0d0a19ac1ee84790902150c05280b1877601747bb40a5818600547b64079816602a405a849d088616341d44067867208a4033898506721a1c362868500f206340dc8819084901e633686cd0d0a0b54936832d069224c2033c067031a1a1c9764067865a0ce403583f1046208ec0a280ad0196019c23d80a501621a1c33686cd16be0dac1a580791d95019e06580ad0cda1b34342806728a624c2033c66d0d9a1a146ff8f0b1dd624c401981d10696019c73f86f31d0646a407640cb815a1b2c342866b0ab2032c2a28181000e24c2065c6870d0a118a056c0ad064e032c1f280ad0cda1b340bb82e1059505de056833901960f7c0bb82cf0d0a1a245a2834282ef091406586850d120f7c0f582cf02ee2d147af84031bf504c601e8e40815b04c405686850d0e072c23d8ec083971a1c3f04131858e02b406586650cd6091c11d82450fe20f8c1ef835f07ca0634a3e8177026214040f580cb07ca1a1c3448ed706260c3c0b440d58d0a1a2464383691ac902b60568139019619b4111945c815b032c334866501aa02b405a8247056103560e580d524110d0e1238f6c8397032c19683df0d961a1c36286890686072c2d485ad01b212a41e88bc486871a143448b451d8d032e12380ca859f1b2c362946d166d0ab6343868910d1032e34386850196159c06582ad0d0a193c02e8f7a855b1a1406583710d0e199433686cd0cd6000c1a182ad046208ec3f883db21f60b3c0c681310a02514c60042cf8d0a3704343868b08aa2b3416785e71daa0db60f78db8859f3bc40f7836c855b0ab416382cf06e219943368373016e04e45c643738d0e1a141ed8002855b1a1c34280cb1d810aa6344868b022d09f6186847a81971a1c34580150c9e3dec1b9827d055a3bbc1bd837d08f60c3431e863716a607bc1188327048a3c3c70182a9222e1d1c38087ab1c660a04065437d9b6619146dd437b8d0e21f46d843738d1200543278f7b09f60054792862d0d0e36cc3458b5308f64ca419689bc86e31a1c78b43659ec6380c1b281ea86db1a1c3428cab17b20da46de43658b160fdc7a5435f8d9a3ca441e43538fa212bc871432988f6368a18ecb4308b6293218ac32301920244931430b8482092c2ee4171984e05c205dc323017629a2184caa90c7e3552152c51d05490bc619180c885cb11ec35480c90ca629640ad89b685b71e14675883301fd027600a841d03da1f4404e8bd485af18ec53042b785420dca153c1750a1d08661da8218844b19340fd8224808b1554022917a8543026c3d882a126d61322150c2a10106026c3d88acf054e026c3d88ec8854f0a840a182a10106026c3d882a701361ec415b42a58a46353a150c4c90d22026c3d88dc301361ac43d88d630a3a0f7c682406f80de0dc2005c06f00150186037806084ff01bc93f427180de11a2133c06f1dd909560378ede847f01bc41f421780de1b8a104c06f0dbd07fe0378b6e83f301bc8f441f380de475a09ed273016604f20f3c63d1449)) (q (ReplayFast.packedGroup 6 0x8e41168051006a1a1c34286890d160164865832d063201ec00a826b00fa1cfc720407d8d0e1a142e58db880f7019c01389db00aa3cec7778e8700660a740d182711ef646f41b28f5907e2119413f4059847208b4033802700a2276c01a86cd051a01dc79d8eef1e4a01641f883651caa3dec7548f5880b308e403380350d9a08b4146807700b2014203bc685002a2b3202cc0671e763bbc03d864f1ef5014611680350472380c00a86850d0e019c6f680271bee36e446f868b08aa03143668de100ee4d8c0f78295051a1ea48658df3063211946ea829d034607ca01ac059006a009c02885f90c023d8c7bd807d045a3bba03ec29f0d0e1a2403d83f107ee3d2c1e5888308720684719407b80660a7c13b941680a300d40284059806a019c2fc8f3a806b08b403380351bda009c79884030bca3b745bd86fb04461d2403e4035806a1794013822300b20fc403d829f045a01f403389db0eee1bf45b686011de101ee2f28035004e016411183f100ce276c342807b00fb184c23d861080f71e6c3bb875f0dfa0b0c5cc8379028a0cfa037c22d1dc90166343868903d601ec2018f470fc618041e5888300a63d9421c8e2b00723b9201ac0270d0e1a2401a81eb00f637c41e588830fc6180421c8dcd00a6381c6f08039853e068201acdfb0102009c36586c50d0a1a241ef83dd0ac6095c18089852819009e013803900fa00d403b86870d0a016201ac03900fa009c03386870d0a00d476e8f2b0b9a016600a8db8806b00e4303802700ce093403783f1004e01f401a80c10072019437d874900b217941f886130c22088c23d405980de0fc4013807d006a00e43438685002a016414f8413282d016601c80150d0a01640378081004e1a24335808f0566432c19684330b0a158a047c6850d0e36e403386cd0d160a349b18f271de1016603783f1004e01f401a80c10072019437d87490dd63ba47a485cd00b2023c34386851b7246e404d90cb1e3d023e1f885e50c2101f6203806f8072181c013806703d6093403e80ad011e114c037408f9be210147a4407d8072181c0138067049a11cc25480cd00df019c36682950d0a0054387806f159901de6f085cd1be101be03381971c46385c1378e1e80b300e430380270149014611c8e02807300e401386870d1211cc028840d03d601646f08ee907f63b849398389061e13b409840598072009c0288687081a07ac2fc85f308e61794344806f00b212a41e580cd00ee019c6f683fb1e5501660f580390bca019c343868900b237b479f8ef907f63fec79591a908a60e2418786f31c461bbc7244059887200e40f585e50d961a1c344805909ea13b41f1803d00fa0c3c03bc07707f637940ec8dcc80fb390c0ec800080ef3bf40ec8e2680b3009c0f5844d110600d402c8efd07f6379202cc5e50d121a2c02c81d10faa1d1c8d487290de601dc6f88df3070e085c06e807d0a3a14441d5803d08f63744196933e80fb1a143448d6109a2147c2828dd113860dd40ac8dd480ef1a1434494570a52152a037c0670072009c028840d0be617e42f28dfb1e6a3dbc783805501820a747fd81d90e8e48a48c38e2f08560334226888306b63d4c7a48439070e11b4213825503f201bc2978f6903363a0427e929c80a3019c34286891c063db402883f10a560f7c03b8445049a08843008ecf185e02c203bceef0066019c79d80c107e2019437c872f0dea1c0436586cd0d8a164c24f807700fa04bc268814d083a14b203ececf0b4205547b984ef1d0d01de36586cd0d8a00f40978077011e3b3a03bceef00ce3cec34386cd0d120a547198275223e0e94551405188e61b2c36686c503d60364939807709da014401e812e807301f401380391c063db487780d90c9e02c60338e031e763bbc7b98f7b018200cc14e81a708de09fa052c067049901f623a802700ce43bc01a80391e96380c79d8eef018201f406b87090b4212ac1f8843900ca1bd43808729223e38cc2388f59070e0e9c36586cd0d8a1a2c7b684d1025e02360b183a080fb3b3c01cc6870d0a10343144035814a37c401f8de0804f01f401a801501960cb419c86850d12009c06a8bb2804f032c0138039065a0ce434286890d1623240c1836914cd00e619683390d0a1a2434581031192060c1b48b5a804f032c0a28067045a009c0b1815d1ba239247218e39018245b2013c0350072032c04683f10162009c27e84ed045a05a4027832d06721a2c33686cd0d120b248f880dd0696067c6ee80e11cce1a143438311109624c2070c0671df23c1c73780c1043d009e303868b0d121fb4013828f240606cc41340b1819600d401c80e10d9619a4332866d0d8a1a1433585a9283a0ebc00a864f01610386332866b0a02056471e4039819600d4046806707b208b401c81631d6e032c046803507b208b401c81631bba032c04683f1006a0f64116803902c6013c33486650c0e18140a280810cda1b340608b990df61bac07080e51d66076c01580e7069650f2072c26d024d038634386890d161a5c16440398cd2199430386050bca05140338dd11c9239347218bfd0de61bd48d4870121ee391440080671c9209b414180010c9200e421c81d31c9d032e06580350d121a2c07081171cad038634386850d121a2c07140cb806a023434386850d121a2c06582a901c63742065c0e107e2) (q (ReplayFast.packedGroup 6 0x1a14344868b01361dd43f8802d007202340718e568073019c366829506f2019c34386850d163cd4717829d04ea1f3c27f890d02b629b2016c02704823ba2005c035004e00c41208167019e07ac0b0806d008200640168047049608dc01c848708f6018430680511dd2019c0328f2b1cea392477c839d0015019614e80651dfa386c1cf81a080cb07443ea87470e3645c2030c0671c663cec7778f0f1a863a1a01cc02700ce1994336830d01360bec18f4035806a009c01881670d961b34362806100d20ea4032883b03d6092c01c812e80d3009c018824102ce019c36686850d1206dc156946d052a0a3424082b51b250196013840f0751018601386cb0d0e1a2404d87750fe216543c284351c3900d63218559006a0054405403580ce1b3401380310482033c0d6818f051a059c3448687006a1d343ba8061049601ea030c9130a422ab201ac0670d9a009c0188241019e06b40c7828d0d0e3cd47748f1f04de092c56187751ed900c634486430d1600c42ac803500ca202c17b803300c10196030802700ce026c035816c80c300d401885590c861a1c0f5803900c2201c2d84061806a07ac01c8055804e092c7b640398a2200f201ac0270d961b34362803503d600e40b28e570a3a0144125812e80a31a1c34494768073009c0338041048210b402c8e490002390411b8e430536068201ac03900b2395c3438689006a2d243ba83df09e100e602c8039004d00d602c80270d961b3436280508063009c018840f006900e60af9202806b0164018803500720154763868909a2342202ac059004e01ac72b80270d961a1c36686c50d1216543ba8051882204ba01cc689007231546a7805500a2393202cc0270d121a2c0b2811680ab102c0134039804e1a1c7af8f4923b6105c7b6809b065100c601a8689004e1a1c0f582a5006200e4a3c8f4880731a2415286870d163d7c8ed83f51a9e0e8c18e40318062009a01ac6cb0d8a16a2019c06b004d00c60698476805f009c343868928f100a6282803c804f00a43458067004e01dc4ed803900b200d43448eaf053600bc1bc833905861d7c37b80650062045c71e402f80b200d401c807700523abc14d802f0fe20c3422486870d9a199c36286890d163aac1218ecf01362c8471e927b028e09b4039818b11623aea017c059004e00d401c807700523abc196806713b60a6c0a280690df61bac160802f00ce276c14d814500d21bec37582c105861a1c1b48ec8805f1a1c21d402980ce009c03b89db0072016401a86870d0a00a41bc83270672194c019826d00aa0a74161875f0dee0194018802e80ab1a1c345829b05861d7c37b8b6d00ca00c41548e410d2e0c442bb8e388067019c4ed8055058a1d7c3ad86f700ca00c4017829b0552394c18880611c72396427e8574805f1a2434580788053019c013807713b600e40f58059006a00a412686070c3e01f401780650eaa505c37e8f03013e0a7c14c875309223c4477a91bd087a3bfa017c68b006200bc0198e41011a385a03ec06713b6021403e829b0d0a1a2c24486870d120adc31f87f51aaa32a46dd876903ae0da4224932d1fed021613b8ed4805300d43438689048600a4787808504da023c3f8814701362c84721408f804e00d4781824300ce01dc4ed803903d61a1c34286890d1605140b180691c863c1c20c86fd007a02643a984ed0872095c2c98496810b090c01a80291e1e009c781806700ee276c01c81eb00b21a1c3448085028a058c0348e4308321bf4018805307121d4ca0b83d3013e1b82042c6890d161fc404d8b2100f3045c721402980ce009c03b89db0072016414d802905821d7c37b922900d217d40a2807880531a14343802908261a1c04d812080531a1c345826d0d2e00a43428489048607b436586650d9a199c36286890cd601f43e8863f1aaa233c5eb832d032a26dc080812e80fb1a14343841280ef01dc6e8807d02c6377203ec0770552374203cc30d0fe101de03b8df10d0a1a246fd84d1007a358427680c280ef01dc12186870d0a04d47014077806a00e40f5806708120932037c4ed0ac500e602c803500ce1a1c34283f1007237940378df100ee09346f086290bca07644418dcc80ef0fc43438689007201bc6f88389259901be01380391bee0fcc6fd4039804e00e403780851ebd01be01c83f10d0e1a241e58027006a3c0c02c86cb0712220c9668ec31c563b942f281d880730fc402c80350d0e1a241fb840300de3c3c77e83cb110603a40da84391c363b5401c8f1080df01bc121818680df016420083f1006a019c3438685049a18a477485e508020fdc1f88b070e8e1c047a486870d120f2c21c911f110638ba02cc0590d121a2c08b806702c63ada02cc0671c921a14344868b00b21e74196847b0d0e1a14344868b091235540818a5880b3019c03c8e4880a3141c01e4035806a009c34386850d16014411c8f6308aa0054037836d00ce009c01a86870d0a014411c8f63045a1b34344868b00ee0a34865832d04d60832028c06700a200d4365866d0d9a1b14345822d04720164136807d2196098c1868327065a0c641a5808f1e763bbc7438275034638cc22b81a9025e0464050408f8d0e1a14344868b002a09ac34386850d121a2c6dc9363022e390203ec26d04721a1c342807b002a3b0203dc0671e763bbc1378f2480b3) (ReplayFast.packedGroup 6 0x43243308b33147e4fcc4cb4065865a0c8c030c3b70aae018400c80ea80c30c8c0918557076e044c0248573252e117a02fc101047a4a4202bc201006900ce02b82bd0065016627a84732629015e01a81af006500d601984c7006600548c08035056e1fec3be84fb17c235746ad85b50bd100d60199181002a07ac28e832317c21aac3fd877d0d5212242458a6114ba4afc532403388f600cc0018bd6806707ac01980350672015c1ff847b0f0a11ec02f87f503620c2202bc339006611ec35481eb00ae14a416d893b01f20ae48714057867200cc02b847b00a9015e00080590aa6015c004847b067200cc8ab87f50fe61e9c03090d501f220cc265806512de0f5a032c36f186101863b4847b0002154c265821d2525016623d833900ae00246758da308f6017c3fe878f1ca236ea02bc33308f60ce402c805680bf455c488405980b211ec1aa40598002153c265403588f600d4199833900af33ac172405597b6296c0ad89b88073137c62740358db60d64019847b0666005401a8bdb05b21a543e8916103da03e42f78039083900d600a86db06b200cc23d833300aa014487080350f62438c3fa876906de03e47628170806b0004019803506b2015424980090aaa3d448e686db00a211ec00a8b6b02ea176c1258ea680ab11ec04e4035802a11ec4f285650db601441b789fc806711ec1998b4c806314940f5402d84461a8c107400980120192010c3a303d5002600489a5005a00c41508021149200cc3fa8d8f0ee2351a019c031149200846a3809b005a015495b81c10a3a07b40f587bd083900c602a8035005a00846a3803314924adc28e844703d500861918055006211ec150809b0fea008420e81ed162a1da43e5905b05fa03e432f84b70cc50086010805711861c0a02bc0091349008600489a500c200c423d82ef0042170c02b81dc806300c402c87b900b20154004841d041607ec461862113490166305800904062692018c1dd006a00244d188bd040e1c0c1778031192a015c02c8c3a80af0b4c381400980aa0c8c0a2805f03d6019402b8067001210740f682d1006a291c59c92c30541019e032802d2652351a02bc05700ca017c6ce81eb0646051402a847b05421fd439a806913a60d8c574806b001205e45918193033214840b5806680d7078c034c05f03d60c8c0a2805500d201ac00481e680d701940349329146101a6032847b00be0a843fa876903d60c8c0a28055265203f418181ed083a00246a3405f80be01960328d9a80bf292401680fd04b614a40348057252232cc357815b27a64f440f6829d0fea1fcc3fe82dd05be10b439a87a70e4a05440a9814f230a017c0d1819102fa1cb439891b3238609a40ff812b06ee15c482b40698a52096c524802d01fa11ec30782a106c21fd43fe87350ed218fc82d872501f607b40f8842d02a6053c02f81990326021c0ce80950dfd019e018832315f2096c659836904f22b5c8028a6a80cb015c1978d9d06d22f1a02ac05500c330fc0188c9700b30d8c6ce40578062325a02ac0550062325c1b48d9c80ab2f1c02a832f1b3501566c58a490d520c8c98580310dba1af41ab84892572365c6a3811d26110146000879280630c9c018403d83621f0201cd0e11d8900c619d80311b3600d623d8d8e80630cec0188d9a806710740f68125178d00c60168bc71492005416c835303be351a016c323167500a60bf8122804f12546888d2880170c8c5a74003861a001a000c003004e01ac344868b022e009c001806b0d0a1a24005806f004e000c01483f10016000436586cd0d8a00f47308e4d048208dc1258e411c86185c0974029804e102c001c001004e1a1c33486650d0a00a40018027005a20ec00580010d9619a433286cd0d8a04bc01e84ed006250ea016c001004e19a43328029006200b2005c0290016000401386870cd21994342868900663db403581571cae08dc30280be8067000401386870cd2199434280328017000401386870cd21994342800b005200ce7b68003800600c611b8604801700a40058ec7035a009c06786850d163db4244808100b61a1c205847f016e00c403580bf09b6054c12087210e4e00cc11e885280630004334866527c100be0188152801700bc013800b01a619943358501081e18ba017c6c50016009c36581670b521c2a016c02f03d61b2c34386850d12000c72a8f4b08b20d9a005c00100ce1b1433286cb0cd219b43358f6f1e6a3a0428085a51ed23d7c14f846f00ae069406281cf075e19bc1f88483047d000601382410002002c34286890d1600b455340338d0e1a1477480351e9100c60d887208053092c0134001804e092c344868b005a045c03386cd00520a54005868500022b32014c685001600b43438031006600a41548e41006b17346dc402980521b2c36686c50d1604bc0468ece806700a43458e4d011a3aea018c027081600a2016c0330053009c36586cd0d8a07ac0188165049600a472b812f07f200bc7264029801651cc01681eb00523b1a000c0671c82392413a80008063002c01380670d9a1a14344868b0482010414a8aa700b2036c720854d1c9100b600580270d0a1a2434580cf02ce09040b0806d0082011c1258aa700ce1b3414a86cb0d0e1b14342812f1c82392472680010b9a09d4560400b806a01540058035004e00c412081670d0e)))) (q (q (ReplayFast.packedGroup 6 0x13d41968323000600cc2ab80eb007e009c032800d00ee001c005806f07161524038403f80060f0403b800701562222019c00300ee001c0558557011613d2013c00300ee00cc1118291004e0f141d89339064600fc539945c807f000c03b800701560a4401383c507624ce40198223006a00342d784bf027a517201ac003065a01da019c0030aae001c03b80ab0e09009e0018077000e02ac2ab866f08b20f04444401589760022006c2bd0005002e001800b064e00ca005c00b0006001c0e28a9c8017005400686bd00060c9400a802d00060c9c019812d06721e6401380550015009e0018077083a07b4191802d0c820d1c3cc86af0fea1ff43b4878f0a6226dc2de806c802b0c9c013400d864e000c03b8033006a0054001810b0d5200347164015806a005400180330186042c0f68077017500d600a8027800601dc54c4015864e000c02b8077064610740f68026800701ec03e81c5002a00d40f580810a520c8c001811700c6193c27d9034806b000c07a401580f601f40e281eb010214a410080350ff61df43fa82510ed20054031826d05e200b4080838d00be0bfc9f7866105be135c01f839d03ea1cf41048267106e20c42f5882e810301f403d8015038a07ac00182f1131e0e3447f407d800600b44db82f1265201f2001c07b010a0ce4001802d01010216196805680fb00b46aa407b9ed600543d887f50ed22f44178807b03da0c0c081807c80f700545e8807b05e2042c0f5838d00fb0b5c4e4407b8612021403e807a810b0bc4081802d14b101f654c86a9066e01f428e81eb005a06fc0018081865a2f5a03ec3150a420ffa03dd26305e1015e0e2805680e300b415087fd0f1e01ec041879902de1664038407b805a00242ca8be71ca201c203bc007006501b66918b32804f00540168b4b004e3d3c0c48c4c805b00b42e191b6805b00b4178847b05421fd412887690b8618dc03e9200805b01b4563847b00ee0ec403d8083005a0faa03bc557158e01b423d80770aae2b1c036847b10820bc415087f5010207b482d80f9052611ac8c19285097e022c04b4081958e01b41ab847b10820a54146808b04c2433c9f8407785da0d5c03b8281069101de19a929708c101b603b863705e211ec15087f5158e01b404187711ab901b631b806d1afd01de2e1920080db11ec2bc82a100ee18dc3fe878f158e31641b181e506b201b47128da880ef0bc423d82a10fea1da43f980091a7a0b8c04085c900ed0206040847b158e020c190408188f60a843fa800904a201ec0f584d3088101f629a8d5c80f701ec196847a80f701ec003847b05421fd4178905b0ed20bfc32f86610cba18dc2e786591ab901ee00382f105f2024203cc543001101de349829680e3327418d8da4809f14140f5403981fa07a2015c02b1aaa020c0388039236e155c382403986ae46dc0418d7900e207ac03b8da30a160c8c5a68039065632a41248331136e296407e85990f821f243b482ba8073020c6bc835705da36e415080390012028c6dd40398d7a0bb41a084bb009e398c1e2803880ef01c4041855300ee1c148db4077810635e41ab82ed0d7a1a8c8db84a31b7236ec15080c30fe617b49b7800880e3001c8db406b883618d2015c02b00d60d5c35e832300e201dc6b082a10fea1cd451c9005065a171a03bc4a31ec101c6035832700e2018c191864f09f60cf4039c11701224062038cd4f06ae1af46b082a100c61fcc6b184fb0dba10c486c84291bde0022035c201108604cc038821907d500ae6d98d5d0056012e130821a8057210432693cb00e204cc01580f105da1af434f806a805704cc6bf88411b8a0c8c24482ab0542030c0f6820b0ffa1e3c03980f914c203f44de86211b524d14004854f00964eb40154073a4960a82038c84105da1af41128e88805b0cbc31b85c3245600b40388d5c805b0d5c041802c80e318dc53082a10fea170c3b8832323a100d6150803480df041c2d64001800209ea036c001092501ae000843680d300041084067800215a2032c0011bb501860008afc809f0004745404980020e3a01dc0010da100de0008682800f0c8c003833d00c100a631387ec800f0c8c01b806513822094003847b03ee39940148799064600241db855708c61abc3fa87690f3e019a01bc029076e155c271834d0245001e4e088250052270c0038e650012317c5318dab054e360a014c03b00ca209401b847b076e048c08680290a26106c003855709c612c407c8e650012270415e84630a661ecc3b59292807700dc091810f019100de15e8ec10053155c1db93c705ea084c09180f9021e01944e0922b0186190486a8488800f39941db8007024600a473b83c1042a024c25f804f0075001e03283b70aae4f1c003803700920cfc17a80931d8101261918048809f04442ab93c70cae024c2dd40498aae00dc00383b700d2048c075804f009248c476040698aae0edc9e382f501262b2201bce651382161c1918037076e1f1a01bd26b0aae2704102862500e21082003c0010aae019401b8f5b000d00de364806513820d1c23d8557076e4f1c73280090dba030c00a86ab0fea1da43cf803702de01a403382f501264bb2034c7fd0f1e030c1738d79014616646d240379cca080c19181bb0aae0edc9e385b3250a012422b9319006d019e3cc85310b2e121422c841b0a66) (q (ReplayFast.packedGroup 6 0x42f404a8fa8804b026436386bf00da01ac032800f02920a2c37284e300ce0054013809700950036002802f006e022c00780350032026419186c90d8e01b403583c1001a0f1400988c509ea0094225814908ae4c7c04280830062156c7d6809b2179009614580f300490036363806b0019001600786c700d6001204cc0350131022e036800f010241849d9808a807b146c01e859880f700bc0168eb880f300d4023807b002e1394339802d00f101ee1d6800f0142058c1f790ef150201ec89140a1803600d4030806f013301ac023402180424cea02cc06b0b51014e010882100b1011602289d100a5025e2ad856b1b590246030806e80cf005c271847f0d0213dc033408f802e003c1f788050725000e132800281170abc0014025804a0fb2043c02502290216012835c81070094211408181e2000a03fc02523f901f69a3800280f71fe40014079a80e000a03bd40f000501ce982800280e3496c001406f8d72000a036c6b7000501ae36b800280d31ad400140658d66000a031c69d0005018634d800280bf0094648405d804a321202cc0251429015e0128ca880ab00944b24053804a2c0a027c025170901360128ca0809707846c24049804a11f2023c025038d01160128a0726e100fe0128c8506d22b5201dc0750062353a014c0b3015202d423a80288027003c1798012806f005c00793650e8500d619e80028067000c019832f176100ce01282eb190900be1978002805b189c001402b8c46000a014d1c50015009e013809b01323e82013cfa9012e42aa012c33b0005008e080802e803f007c4cf89b2803f15ac0124019802e506499a84e4802f000c36385570aa6005c35c8673003e008c00c8a988047000c36380170d7219cc00f8557001e009c01180f11531009e00186c7002e1ae433985570ce20c2c00f8a98804b157c4ca40178006189c0018623002d006e30e8002802f1b9c00b801b097a003c00e40178aae137421f942110d6005c094401f802e006c00184e10aa6155c007833b067a071c01386270c46092c00f8024804f155c00186c70d7219c465a91b68037000c00784e327e21b1c191833d0c96006c00e86b90d3602140638740803b000c313861d07d5006e001824104861ae434d80848033000c07884a6802f000c007801d0da61b1c00b8711077e139c0218028802f000c36986c7003a003c00b84e7008622241f5861d0045005e36985530036005c00c808b094e1b4c029804d0c8e011c363800f048e008e00186b90d36029a00fc0030aae1b041e79421027e0c8c34f83170091004e337800b802a01e2001c00b005a000c016832706461224902807f004e008a001c00300e100363378459000b016425340038016140c015803f0ada0bb417c800d00be01ec02a900511ba093c0018065000a021c02b40058966003401980050f4a1f6426a804f24d61f94035807c800b05ac002805e8007012c1ab884505da1af400985b70c9e017419680730aaa000a009d22700d1001639d8756800700b40078035064601bc08b8489000a1af4001833f00da0bb401d8037002604dc46e800b001a098412f80450a8d004e17686a5010201d401680050d7a004c03088570f4a1dbc18181ed00c6006426280bd003e3d02031c06d285a0d3c068825f00160034022c49b039900de17686a500da00b40b9813901ee19f426193bd001600348b780ee800700d4001833e803f168c0a44003805a0014422803300061f1c00f8396802702340488f40801f004c007800a8027050c0094027808a174402f402386720202009c00d001f0cf40078e190d8e12d49a3861d0045003e0098037004e003c3724027867a00dc191869d004e2a0c11386c70f11003e25c85570da64fc434e833d064600dc009800f0a0246fc089400f878200dc9cd861d0d3a1ae41e080630aae009c19e803727360b3425c86d30646004c19d808f051217f40e386c9263e10bc0078031208241e4188848e80c7009c34e80370dae501c3c5856e806f004c1a24023a0b238a4009869d004e04ea009c06300ee004c70c84b51c521b3c53f83c9076a17640579388802701dc031814301e21a7425c81110212004c4a6803705d20c1c0118ff480ef018c19e80f10d3a009c11386230969018e19e814301e21a748e386150b6e0f8c35f84b51eea44f42ee830505460f82013c32f00c6050c0134063810601da024c0490c95009e1978083004d00ae03185c300aa1334038802b06d2011204fc0e7285900d6016833b0069023e25a84150d7e06f2009d2a1002501e60478078813b0fdc0f5409b880607aa04cc3f503d5025e1fe81ea812b10140f540938a1607aa004c545001102462be8008811f153c004408d89820022045c5570209021e0819152810b1fb40e440038c6e000c6dc40818006270a03ec0031b8101ee001922080ef000c54f407180060a12037c003154d0176001805c80db000c47140658006360a031c003196d017e0018a6280af000c6d540558006372a022c00317d100fe0018d60806b000c0068045245500ce0018dc4805b000c564402780063b02006c0032791002e91580038006003415e800b15390036976800b801602e420e400b801a0804001800703d601dc055802d006a03fc04d82432112000c03b8007015600d42ab800b0646070c0fe400d8006155c03b80070156) (ReplayFast.packedGroup 4 0x46b1914b0eda1dfc8e0800522961db43c7877f10ae4b3c2588145061a018c03b806f0d8e0da400385590fba36b2003c0630b1e0022002c3691b09000e0198001800a000c04880150002003c00f8013285239da000c00d0002003c01a82be800300dc00580130006003c00b84e5000e1f7c059809f0006001403786750026005c271800120060d44024870700f5001e0038005000601bc33a80810002400c97640078026005c27280070016039c2d5942c8017003c00c941d00150066001800f011e00a40538003001e163200ac0a10026003c00b84e300f24d92009c003000a01ca001c02d003600da000c02f006a000c0008593008d000600080070031000600280250002004c001800f0106024c2ad859301be421a000c069002e000c2c9800f09c619e434080150496037c04180930ab63eb4857809d000242f2001c0850aa60074001801e803b02142a98005003a028401b401d801e01e42718673097a0074037402580de018401b400380b200140079429101e000a00fc00527cd006604084cf0c7a0d52002c005001b001c04091b6800b00d40028041046e003c19186c700da00dc27a808b0a72010c37280ea800b00d401b808b000a0034007802f00321afc03580650cde009412e801f05e6019a00fc06d00d6003c005801f2186))) (q (ReplayFast.packedGroup 3 0xc8c28b8005800e0014017804e800f0014004800b00d600340038005005e2ef4007848f00222032007ca7913d622148a48038801b00140064009800a00340038009000a4df40178bbc801b00040178bb0800f0024002800d001e00040a2802f1762146c01e86310ab2001a007c001001a01dc00282f9028a00ec0178bb10362008c39087c100b6053c2ce8117008e047c04d8118801b01dc002800b805e2f3a004c005005e2faa003c08d00fa1b1c003400580020024002805d05b24b041cd808700e201fa004c001000a0174284851b00be01dc026400586d2001400485090a3636b403b8d8480130004175400586d2) (q (ReplayFast.packedGroup 2 0xb64001805d00a6015a001c2d906d236ec0108002801b00b40018075001700bc01a805512820da44e24009a3a2001e0158005806a00144e28055005e0da44a04005864600041178009064600bc002800700d601140288780801300040028323168600bc004851b028a011c08b90148013000401f8b2e800f) (ReplayFast.packedGroup 1 0x19180050002001c01780350012092c123823904860034005800317ae2ec4080863f022e409c80e8f8701124082001c0010016003401680070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35415 : (runProg 6 (evenMask 217) (s35415,get4 s35415 0) p35415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h31 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7053 u16 16),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z4977 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,Z5519,Z1836,Z1836⟩,⟨(R u99 Z2658 99),Z6020,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z267,Z4388,(R (R Z7475 u16 16) u108 108),Z267⟩,⟨Z1105,Z5227,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5611,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2963 121),(R Z6218 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z456,(R Z4749 u78 78),Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),Z5350,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u108 108),(R (R Z5704 u117 117) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,Z6428,Z3373,Z3373⟩⟩,⟨⟨Z641,(R (R Z4856 u56 56) u120 120),Z641,Z641⟩,⟨(R u92 Z1651 92),Z5437,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2434,(R (R Z5813 u117 117) u127 127),Z2434,Z2434⟩,⟨Z3615,(R Z6716 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4056 u78 78),(R Z7103 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1882,(R Z5541 u127 127),Z1882,Z1882⟩,⟨Z2706,Z6056,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z317 7),(R Z4456 u117 117),(R Z7684 u108 108),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5267 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R (R Z5635 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u121 Z3058 121),(R Z6280 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z503,Z4790,Z503,Z503⟩,⟨(R u92 Z1421 92),Z5373,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2258,(R Z5737 u127 127),Z2258,Z2258⟩,⟨Z3433,(R Z6480 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),Z4876,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5458,Z1724,Z1724⟩,⟨Z2489,(R Z5839 u117 117),Z2489,Z2489⟩,⟨Z3710,Z6860,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,(R (R Z7198 u16 16) u108 108),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u54 Z1930 54),Z5564,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6114,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4639 u56 56) u120 120),(R Z7845 u108 108),(R u7 Z340 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5301,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R Z5659 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),(R Z6328 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4810 u56 56) u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1447,Z5398,Z1447,Z1447⟩,⟨Z2336,(R (R Z5758 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3491,Z6532,Z3491,Z3491⟩⟩,⟨⟨Z804,(R (R Z4900 u117 117) u127 127),Z804,Z804⟩,⟨Z1754,Z5481,Z1754,Z1754⟩,⟨(R Z2556 u117 117),(R (R Z5866 u56 56) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3759,Z6895,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4304 u56 56) u120 120),Z7309,(R Z162 u20 20)⟩,⟨Z1054,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z1054,Z1054⟩,⟨(R Z1976 u118 118),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2947 57),Z6166,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4723 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5326 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z5679 u127 127),Z2180,Z2180⟩,⟨Z3318,Z6370,Z3318,Z3318⟩⟩,⟨⟨Z583,Z4831,Z583,Z583⟩,⟨(R u31 Z1556 31),Z5420,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2405,(R (R Z5786 u56 56) u120 120),Z2405,Z2405⟩,⟨Z3548,Z6680,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z849 65),(R Z4953 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1803 99),(R Z5502 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2611 u118 118),Z5974,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3823,Z6971,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R Z7064 u108 108),(R u1 Z10 1)⟩,⟨Z908,(R Z4981 u78 78),Z908,Z908⟩,⟨(R u99 Z1847 99),(R (R Z5529 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2668,Z6028,Z2668,Z2668⟩⟩,⟨⟨Z289,(R Z4407 u117 117),(R (R Z7484 u16 16) u108 108),Z289⟩,⟨Z1116,(R Z5243 u117 117),Z1116,Z1116⟩,⟨Z2035,(R Z5616 u127 127),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6228,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,Z4775,Z476,Z476⟩,⟨(R u92 Z1328 92),Z5354,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2246,Z5709,Z2246,Z2246⟩,⟨Z3382,(R Z6436 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u78 78),Z4861,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5442 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2449,Z5817,Z2449,Z2449⟩,⟨Z3620,Z6747,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u78 78),(R Z7148 u108 108),(R u65 Z33 65)⟩,⟨(R Z969 u67 67),(R (R (R Z5009 u56 56) u78 78) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1894,(R (R Z5548 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2713 u120 120),Z6080,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4543 u56 56) u120 120),(R Z7808 u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R (R Z5640 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨Z518,(R Z4795 u117 117),Z518,Z518⟩,⟨(R u92 Z1426 92),Z5377,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2262,(R Z5742 u127 127),Z2262,Z2262⟩,⟨Z3441,Z6492,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R Z4882 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R Z5463 u127 127),Z1735,Z1735⟩,⟨(R Z2503 u108 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3725,Z6875,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R Z7234 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1940 54),Z5570,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2848 u56 56),Z6126,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4664 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5308 u117 117),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z5665,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R (R Z6336 u16 16) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,Z4815,Z550,Z550⟩,⟨(R Z1495 u95 95),Z5403,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2346,(R Z5767 u127 127),Z2346,Z2346⟩,⟨Z3501,(R Z6614 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1758,(R Z5487 u127 127),Z1758,Z1758⟩,⟨(R u54 Z2567 54),(R (R Z5871 u117 117) u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3764,Z6899,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4320,(R Z7349 u108 108),(R Z166 u20 20)⟩,⟨(R Z1074 u117 117),Z5197,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),Z5590,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6176 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4732 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5332,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R Z5686 u127 127),Z2187,Z2187⟩,⟨Z3325,(R Z6386 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z594 u108 108),(R Z4837 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u31 Z1560 31),Z5424,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2412,(R (R Z5793 u56 56) u120 120),Z2412,Z2412⟩,⟨Z3564,(R Z6690 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4962 u78 78) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5506 u56 56) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2634 u35 35),Z5982,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3833,Z7026,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3976 u78 78),(R Z7076 u16 16),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z4985 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1854 99),Z5533,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6040,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z296,(R (R Z4412 u56 56) u120 120),(R Z7561 u108 108),Z296⟩,⟨(R Z1126 u118 118),(R Z5254 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2053 u56 56),(R (R Z5622 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),Z6240,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,Z4782,Z486,Z486⟩,⟨(R u31 Z1358 31),Z5361,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2250,(R Z5716 u127 127),Z2250,Z2250⟩,⟨Z3388,Z6446,Z3388,Z3388⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4866,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5447,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2453 u127 127),(R Z5827 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3665,(R Z6788 u16 16),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4105 u78 78) u117 117),(R Z7167 u108 108),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5013 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1919,Z5553,Z1919,Z1919⟩,⟨(R u54 Z2729 54),Z6092,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4564,(R Z7813 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5279,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6300 u16 16),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z526,Z4799,Z526,Z526⟩,⟨(R u92 Z1430 92),Z5383,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2310,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2310,Z2310⟩,⟨Z3447,Z6514,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R (R Z5470 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,Z6884,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u127 127),(R Z7287 u108 108),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5038 u78 78) u117 117),Z1025,Z1025⟩,⟨Z1961,Z5575,Z1961,Z1961⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6148,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4699 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z5313,Z1222,Z1222⟩,⟨Z2151,Z5670,Z2151,Z2151⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6344 u16 16),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4820,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1499 u95 95),(R (R Z5409 u56 56) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u126 Z2382 126),Z5772,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z6656,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R Z4941 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5492,Z1762,Z1762⟩,⟨(R Z2584 u58 58),Z5958,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3795,Z6918,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),(R Z7394 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5205 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z5598,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6184,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4739 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5339 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u35 35),Z5691,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3341,Z6398,Z3341,Z3341⟩⟩,⟨⟨Z605,Z4842,Z605,Z605⟩,⟨(R u31 Z1569 31),(R (R Z5428 u56 56) u120 120),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2418,(R Z5798 u117 117),Z2418,Z2418⟩,⟨Z3572,(R Z6700 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z884,(R Z4966 u78 78),Z884,Z884⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨Z2643,Z5998,Z2643,Z2643⟩,⟨Z3854,(R Z7032 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R Z7081 u16 16),(R u65 Z21 65)⟩,⟨Z943,(R (R Z4990 u78 78) u127 127),Z943,Z943⟩,⟨(R Z1870 u108 108),Z5537,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2696 84),Z6048,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4417 u127 127),(R Z7627 u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z5630,Z2057,Z2057⟩,⟨(R u57 Z3030 57),Z6262,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z490,Z4786,Z490,Z490⟩,⟨(R u92 Z1375 92),Z5367,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2254,(R Z5731 u127 127),Z2254,Z2254⟩,⟨Z3425,Z6462,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4872 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5834 u117 117) u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3691,(R Z6825 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4120 u78 78) u127 127),Z7176,(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1924,Z5559,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6102,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z334,(R (R Z4611 u56 56) u120 120),(R Z7839 u108 108),Z334⟩,⟨(R Z1177 u95 95),(R (R Z5295 u56 56) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2112 121),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3118 u108 108),(R Z6308 u16 16),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z538,Z4806,Z538,Z538⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5391,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z6524,Z3456,Z3456⟩⟩,⟨⟨Z791,(R Z4893 u127 127),Z791,Z791⟩,⟨Z1750,Z5476,Z1750,Z1750⟩,⟨(R u121 Z2541 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,Z6888,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4284,(R Z7295 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1047,Z1047⟩,⟨(R Z1971 u118 118),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6158,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4716 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5320,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5674,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z6354,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4825 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u126 Z1541 126),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z5778 u127 127),Z2401,Z2401⟩,⟨Z3524,Z6666,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1794 99),Z5497,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2602,Z5966,Z2602,Z2602⟩,⟨Z3809,(R Z6934 u16 16),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4372,(R (R Z7419 u16 16) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1092 54),(R (R Z5219 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5604 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2959 121),Z6202,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R Z4745 u78 78),Z440,Z440⟩,⟨Z1288,Z5344,Z1288,Z1288⟩,⟨(R u99 Z2230 99),Z5696,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3355,Z6406,Z3355,Z3355⟩⟩,⟨⟨Z620,Z4847,Z620,Z620⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨Z2426,(R (R Z5804 u56 56) u120 120),Z2426,Z2426⟩,⟨Z3609,Z6708,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z894 84),(R Z4971 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1832,Z5514,Z1832,Z1832⟩,⟨(R u99 Z2649 99),Z6012,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3861,Z7041,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,Z7054,(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R Z4978 u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1837,(R Z5520 u127 127),Z1837,Z1837⟩,⟨(R u99 Z2659 99),Z6022,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z268,Z4392,(R (R Z7479 u16 16) u108 108),Z268⟩,⟨Z1108,(R Z5231 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5613 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z6222,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,(R (R Z4750 u78 78) u127 127),Z459,Z459⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5351 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2243,(R (R Z5705 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3375,Z6430,Z3375,Z3375⟩⟩,⟨⟨Z644,Z4857,Z644,Z644⟩,⟨(R Z1656 u95 95),(R Z5439 u117 117),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2438,(R (R Z5814 u56 56) u120 120),Z2438,Z2438⟩,⟨Z3616,(R Z6727 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u78 78),Z7107,(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z5001 u78 78) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z5543,Z1885,Z1885⟩,⟨(R u84 Z2707 84),Z6058,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4459 u56 56) u120 120),(R Z7719 u108 108),(R u71 Z318 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5268,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2071,Z5636,Z2071,Z2071⟩,⟨(R u121 Z3059 121),Z6284,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4791,Z514,Z514⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5374,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2259,(R Z5739 u117 117),Z2259,Z2259⟩,⟨Z3434,Z6484,Z3434,Z3434⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4877,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1726,Z5459,Z1726,Z1726⟩,⟨Z2490,(R (R Z5840 u56 56) u120 120),Z2490,Z2490⟩,⟨Z3713,Z6861,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R Z7200 u16 16),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5027 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1931,(R Z5565 u127 127),Z1931,Z1931⟩,⟨Z2825,Z6118,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4640 u56 56) u120 120),Z7846,(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5302 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),(R (R Z5660 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R Z6330 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4812 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u31 Z1458 31),(R (R Z5400 u56 56) u120 120),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2342,Z5759,Z2342,Z2342⟩,⟨Z3495,Z6606,Z3495,Z3495⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4901 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1755,Z5483,Z1755,Z1755⟩,⟨Z2560,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2560,Z2560⟩,⟨Z3760,Z6896,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R Z4311 u127 127),Z7320,Z163⟩,⟨Z1070,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1070,Z1070⟩,⟨Z1977,(R Z5586 u127 127),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4724 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5327,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2183 u108 108),Z5680,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,Z6380,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z584 92),Z4833,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u31 Z1557 31),Z5421,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2406,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2406,Z2406⟩,⟨Z3550,Z6682,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R Z4958 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1805 99),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2612 u118 118),Z5976,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3824,(R Z6988 u108 108),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R Z7068 u16 16),(R u1 Z12 1)⟩,⟨Z909,(R Z4982 u78 78),Z909,Z909⟩,⟨(R u99 Z1848 99),Z5530,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2669,Z6030,Z2669,Z2669⟩⟩,⟨⟨Z292,(R Z4408 u117 117),(R (R Z7485 u16 16) u108 108),Z292⟩,⟨Z1119,(R (R Z5244 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2041,Z5618,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6232,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z480,Z4777,Z480,Z480⟩,⟨Z1339,Z5356,Z1339,Z1339⟩,⟨Z2247,Z5710,Z2247,Z2247⟩,⟨Z3384,Z6438,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u78 78),Z4862,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),Z5443,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),(R (R Z5820 u56 56) u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3633,(R Z6749 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4088 u78 78),Z7158,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z997 84),(R Z5010 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z5549,Z1897,Z1897⟩,⟨(R u54 Z2722 54),Z6082,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4544 u56 56) u120 120),Z7809,(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5275,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2080 u120 120),Z5641,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6294 u16 16),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4796 u56 56) u120 120),Z519,Z519⟩,⟨(R u92 Z1427 92),(R (R Z5379 u56 56) u120 120),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2264,(R Z5743 u117 117),Z2264,Z2264⟩,⟨Z3443,Z6502,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),Z4883,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1737,Z5465,Z1737,Z1737⟩,⟨(R Z2505 u108 108),(R (R Z5850 u56 56) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3727,Z6876,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u117 117),(R Z7244 u108 108),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5035 u78 78) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1951,(R Z5571 u127 127),Z1951,Z1951⟩,⟨(R Z2849 u56 56),Z6128,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4668,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2131,Z5666,Z2131,Z2131⟩,⟨(R u126 Z3205 126),(R Z6338 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,Z4816,Z555,Z555⟩,⟨(R Z1496 u95 95),(R Z5404 u117 117),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2347,Z5768,Z2347,Z2347⟩,⟨Z3503,Z6622,Z3503,Z3503⟩⟩,⟨⟨Z809,(R Z4937 u78 78),Z809,Z809⟩,⟨Z1759,Z5488,Z1759,Z1759⟩,⟨(R u54 Z2573 54),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3776,Z6900,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4328,(R Z7384 u108 108),(R u84 Z187 84)⟩,⟨(R Z1075 u117 117),Z5200,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z5591,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6178,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4735 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u108 108),Z5687,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,Z6390,Z3326,Z3326⟩⟩,⟨⟨Z599,Z4838,Z599,Z599⟩,⟨(R u31 Z1562 31),Z5425,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2413,Z5794,Z2413,Z2413⟩,⟨Z3566,(R Z6692 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R (R Z4963 u56 56) u78 78) u120 120),Z859,Z859⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2635,Z5984,Z2635,Z2635⟩,⟨Z3835,(R Z7027 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3984,(R Z7077 u16 16),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z4986 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1856,Z5534,Z1856,Z1856⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6042 u16 16),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4413,(R Z7562 u108 108),(R Z297 u78 78)⟩,⟨(R Z1127 u118 118),(R (R Z5255 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2054 u56 56),(R Z5624 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),Z6244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4783 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1365 u28 28),(R Z5362 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2251,Z5718,Z2251,Z2251⟩,⟨Z3390,Z6448,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4867 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5448,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2454,(R (R Z5829 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3668,(R (R Z6789 u16 16) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4108 u78 78) u117 117),(R Z7168 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z5014 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1920 u117 117),(R Z5555 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2735,Z6094,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4579 u56 56) u120 120),(R Z7833 u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5282 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z5648 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u92 Z3104 92),(R Z6302 u16 16),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z529,Z4800,Z529,Z529⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5384,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5748 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z6516,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R Z4888 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5471,Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z6885,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4256,(R Z7288 u108 108),(R u65 Z71 65)⟩,⟨Z1032,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1032,Z1032⟩,⟨Z1963,(R Z5576 u127 127),Z1963,Z1963⟩,⟨(R (R Z2874 u117 117) u120 120),Z6150,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4700 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1225 84),Z5314,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5671 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u31 Z3231 31),(R Z6348 u16 16),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4822 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 Z1530 126),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),(R Z5775 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z6658 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4944 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5493 u127 127),Z1763,Z1763⟩,⟨Z2589,Z5960,Z2589,Z2589⟩,⟨Z3799,Z6920,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4359 u56 56) u120 120),(R Z7406 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5214,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5601,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2956 121),Z6188,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4741 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5340,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z5692 u127 127),Z2212,Z2212⟩,⟨Z3351,Z6400,Z3351,Z3351⟩⟩,⟨⟨Z606,Z4843,Z606,Z606⟩,⟨(R u31 Z1574 31),Z5429,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2423,(R (R Z5799 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3589,Z6702,Z3589,Z3589⟩⟩,⟨⟨(R Z885 u20 20),(R Z4967 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1829,Z5511,Z1829,Z1829⟩,⟨(R u99 Z2645 99),Z6006,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3858,(R Z7033 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,Z7083,(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z4993 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5538 u117 117),Z1871,Z1871⟩,⟨Z2700,Z6050,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),(R Z4419 u127 127),(R Z7628 u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5264 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5631 u127 127),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6264,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4787,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 Z1376 92),(R Z5369 u117 117),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2255,Z5732,Z2255,Z2255⟩,⟨Z3427,Z6472,Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R Z4873 u56 56) u120 120),Z705,Z705⟩,⟨Z1712,(R Z5453 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5835 u56 56) u120 120),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3696,Z6838,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4192,(R Z7184 u108 108),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5020 u78 78) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1925,Z5560,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6108,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4616,Z7841,(R u7 Z335 7)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z5652 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6318 u16 16),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z540 u67 67),Z4807,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5394 u56 56) u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2321 u61 61),(R Z5752 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,Z6526,Z3458,Z3458⟩⟩,⟨⟨Z794,(R (R Z4895 u56 56) u120 120),Z794,Z794⟩,⟨Z1751,(R Z5477 u117 117),Z1751,Z1751⟩,⟨(R u121 Z2542 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,Z6889,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u117 117),(R Z7296 u16 16),Z141⟩,⟨Z1049,(R (R Z5046 u78 78) u127 127),Z1049,Z1049⟩,⟨(R Z1973 u118 118),(R Z5582 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2940 57),Z6160,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,(R (R Z4719 u117 117) u127 127),Z386,Z386⟩,⟨(R u57 Z1242 57),(R Z5323 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5676 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6356,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z577,Z4826,Z577,Z577⟩,⟨(R u126 Z1544 126),(R Z5417 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,(R (R Z5780 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3545,Z6668,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R Z4950 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1796 99),(R Z5498 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2607 u118 118),Z5968,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3818,(R Z6941 u16 16),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4376,(R (R Z7430 u16 16) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1095 54),Z5220,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2018 71),(R (R Z5605 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6212,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,(R Z4746 u78 78),Z446,Z446⟩,⟨Z1296,Z5345,Z1296,Z1296⟩,⟨(R u99 Z2232 99),(R (R Z5699 u56 56) u120 120),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩,⟨⟨Z623,(R Z4848 u127 127),Z623,Z623⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5434,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2427,(R Z5806 u127 127),Z2427,Z2427⟩,⟨Z3610,Z6710,Z3610,Z3610⟩⟩,⟨⟨Z897,(R Z4972 u78 78),Z897,Z897⟩,⟨Z1833,Z5515,Z1833,Z1833⟩,⟨(R u99 Z2651 99),(R Z6014 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3862,Z7047,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7056,(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z4979 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,Z5524,Z1838,Z1838⟩,⟨Z2661,Z6024,Z2661,Z2661⟩⟩,⟨⟨Z269,Z4396,(R Z7481 u16 16),Z269⟩,⟨Z1110,(R Z5234 u127 127),Z1110,Z1110⟩,⟨Z2030,(R (R Z5614 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6224,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z469,Z4771,Z469,Z469⟩,⟨(R u92 Z1317 92),Z5352,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2244,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2244,Z2244⟩,⟨Z3378,Z6432,Z3378,Z3378⟩⟩,⟨⟨(R Z646 u78 78),Z4859,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1659,(R (R Z5440 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2440,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2440,Z2440⟩,⟨Z3618,(R Z6733 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u78 78),(R Z7114 u108 108),(R u65 Z31 65)⟩,⟨Z958,(R Z5004 u78 78),Z958,Z958⟩,⟨Z1888,Z5544,Z1888,Z1888⟩,⟨(R u84 Z2708 84),Z6060,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4468 u127 127),(R Z7723 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z5637 u127 127),Z2074,Z2074⟩,⟨(R u121 Z3060 121),Z6286,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,Z4792,Z515,Z515⟩,⟨(R u92 Z1424 92),Z5375,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2260,(R (R Z5740 u56 56) u120 120),Z2260,Z2260⟩,⟨Z3437,Z6486,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4880 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R Z5460 u117 117),Z1729,Z1729⟩,⟨(R Z2501 u108 108),(R Z5842 u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3715,(R Z6870 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R Z7211 u108 108),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5029 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u54 Z1934 54),(R Z5568 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2836,Z6122,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),(R Z4645 u127 127),(R Z7849 u108 108),(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5304 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z5661,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R Z6332 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,Z4813,Z546,Z546⟩,⟨(R u31 Z1461 31),Z5401,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2344,Z5761,Z2344,Z2344⟩,⟨Z3498,Z6608,Z3498,Z3498⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1756,(R Z5484 u117 117),Z1756,Z1756⟩,⟨Z2563,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2563,Z2563⟩,⟨Z3762,(R Z6897 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4312 u127 127),Z7332,(R Z164 u20 20)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z5587,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6172,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z5329,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u108 108),(R (R Z5684 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,Z6382,Z3322,Z3322⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4835 u56 56) u120 120),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u31 Z1558 31),Z5422,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2407,(R Z5788 u127 127),Z2407,Z2407⟩,⟨Z3551,Z6686,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z853 65),(R Z4960 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1808 99),(R Z5504 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3825,Z7022,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R Z7069 u16 16),(R u1 Z13 1)⟩,⟨Z915,(R Z4983 u78 78),Z915,Z915⟩,⟨(R u99 Z1850 99),(R Z5531 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2674,Z6032,Z2674,Z2674⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4409 u56 56) u120 120),(R Z7486 u16 16),(R Z294 u78 78)⟩,⟨(R Z1124 u118 118),Z5245,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2048,Z5619,Z2048,Z2048⟩,⟨Z3018,(R Z6234 u16 16),Z3018,Z3018⟩⟩,⟨⟨Z481,Z4778,Z481,Z481⟩,⟨Z1341,Z5357,Z1341,Z1341⟩,⟨Z2248,(R (R Z5714 u56 56) u120 120),Z2248,Z2248⟩,⟨Z3385,Z6440,Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z4864 u117 117),Z651,Z651⟩,⟨(R u65 Z1694 65),Z5444,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z5821,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3635,(R Z6760 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,(R Z4096 u78 78),(R Z7159 u108 108),Z35⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5011 u78 78) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1899,(R Z5550 u127 127),Z1899,Z1899⟩,⟨(R u54 Z2723 54),Z6084,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4552 u127 127),Z7810,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5276 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R Z5642 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6296 u16 16),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4797,Z522,Z522⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5380,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2268,(R (R Z5744 u56 56) u120 120),Z2268,Z2268⟩,⟨Z3445,Z6504,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R Z4885 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,Z5466,Z1740,Z1740⟩,⟨(R Z2506 u108 108),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3729,(R Z6878 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4244 u56 56) u120 120),(R Z7279 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R Z5036 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1954,(R Z5573 u117 117),Z1954,Z1954⟩,⟨(R Z2850 u56 56),Z6138,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4683 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,(R Z5668 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z6340 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,Z4818,Z561,Z561⟩,⟨(R Z1497 u95 95),(R (R Z5405 u56 56) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u126 Z2377 126),(R Z5770 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z6626,Z3505,Z3505⟩⟩,⟨⟨(R Z810 u78 78),(R Z4938 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1760,(R Z5490 u117 117),Z1760,Z1760⟩,⟨Z2576,Z5954,Z2576,Z2576⟩,⟨Z3784,(R Z6913 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4340,(R Z7388 u108 108),(R Z189 u67 67)⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5594 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6180,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4737 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5337 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z5689 u117 117),Z2189,Z2189⟩,⟨Z3328,Z6392,Z3328,Z3328⟩⟩,⟨⟨Z602,Z4839,Z602,Z602⟩,⟨(R u31 Z1563 31),Z5426,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2415,(R Z5795 u127 127),Z2415,Z2415⟩,⟨Z3569,(R Z6694 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z864,(R Z4964 u78 78),Z864,Z864⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5508 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2637 u35 35),Z5986,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3837,Z7030,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3988,(R (R Z7078 u16 16) u108 108),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4988 u56 56) u78 78) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,Z5535,Z1857,Z1857⟩,⟨Z2694,(R Z6044 u16 16),Z2694,Z2694⟩⟩,⟨⟨(R Z298 u78 78),Z4415,(R Z7574 u108 108),(R Z298 u78 78)⟩,⟨(R Z1128 u118 118),Z5260,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2055 u56 56),Z5626,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),Z6248,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4784,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 Z1369 92),Z5365,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2252,(R (R Z5722 u56 56) u120 120),Z2252,Z2252⟩,⟨Z3422,Z6450,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4869,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5450 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2459,(R Z5831 u127 127),Z2459,Z2459⟩,⟨Z3670,(R Z6791 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7169 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z1003 84),(R Z5015 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1921 u117 117),(R (R Z5556 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2745 u61 61),Z6098,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4584,(R Z7837 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R (R Z5649 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u92 Z3106 92),(R Z6304 u16 16),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z532,Z4801,Z532,Z532⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5387 u56 56) u120 120),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5749 u117 117) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,(R Z6518 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z754 u95 95),(R Z4890 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1746,(R Z5472 u127 127),Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z5858 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3739,(R Z6886 u16 16),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4260,(R Z7289 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5041 u78 78) u127 127),Z1044,Z1044⟩,⟨Z1965,(R (R Z5578 u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6152,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),Z5317,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5672,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6350,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4823 u56 56) u120 120),Z573,Z573⟩,⟨(R u126 Z1533 126),(R (R Z5414 u117 117) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2388 126),(R (R Z5776 u56 56) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,(R Z6660 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z4945 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R Z5495 u117 117),Z1764,Z1764⟩,⟨Z2590,Z5962,Z2590,Z2590⟩,⟨Z3800,Z6921,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R (R Z7407 u16 16) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5602,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6190,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4742 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5341,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u35 35),Z5693,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3352,Z6402,Z3352,Z3352⟩⟩,⟨⟨Z609,(R Z4845 u117 117),Z609,Z609⟩,⟨(R u31 Z1578 31),(R Z5430 u127 127),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨Z2424,Z5800,Z2424,Z2424⟩,⟨Z3596,Z6704,Z3596,Z3596⟩⟩,⟨⟨(R Z887 u20 20),(R Z4968 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,Z5512,Z1830,Z1830⟩,⟨Z2646,Z6008,Z2646,Z2646⟩,⟨Z3859,Z7037,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R Z7091 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z4995 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,(R (R Z5539 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u84 Z2701 84),Z6052,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4420 u127 127),(R Z7674 u108 108),(R u7 Z315 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5265 u56 56) u120 120),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2061,Z5632,Z2061,Z2061⟩,⟨(R u121 Z3047 121),Z6272,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4788,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1377 92),(R (R Z5370 u56 56) u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2256,(R Z5734 u117 117),Z2256,Z2256⟩,⟨Z3428,Z6476,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4874,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,Z5456,Z1714,Z1714⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3707,Z6858,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4196,Z7185,(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R Z5022 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u54 Z1927 54),(R Z5562 u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6110 u16 16),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4628,(R Z7843 u108 108),(R u7 Z337 7)⟩,⟨Z1196,(R Z5299 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z5654,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6320 u16 16),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z541 u67 67),Z4808,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5396 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2332,Z5754,Z2332,Z2332⟩,⟨Z3488,Z6528,Z3488,Z3488⟩⟩,⟨⟨Z802,(R (R (R Z4898 u56 56) u117 117) u120 120),Z802,Z802⟩,⟨Z1752,(R (R Z5478 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R Z5862 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,Z6890,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4301 u56 56) u120 120),(R (R Z7303 u16 16) u108 108),Z156⟩,⟨Z1050,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1050,Z1050⟩,⟨(R Z1974 u118 118),(R (R Z5583 u117 117) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2941 57),Z6162,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R (R Z4720 u117 117) u127 127),Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R Z5324 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,(R (R Z5677 u56 56) u120 120),Z2167,Z2167⟩,⟨(R (R Z3315 u120 120) u127 127),Z6358,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u92 Z578 92),Z4828,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u31 Z1554 31),Z5418,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2403,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2403,Z2403⟩,⟨Z3546,Z6672,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1797 99),(R Z5499 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2608 u118 118),(R Z5970 u16 16),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3821,(R (R Z6942 u16 16) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4380,(R (R Z7440 u16 16) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5223,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5606,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6214,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z452,(R (R Z4747 u78 78) u117 117),Z452,Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5348 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2233 99),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3359,Z6418,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4850,Z625,Z625⟩,⟨(R u92 Z1644 92),Z5435,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2428,(R (R Z5808 u56 56) u120 120),Z2428,Z2428⟩,⟨Z3611,Z6712,Z3611,Z3611⟩⟩,⟨⟨(R u84 Z901 84),(R Z4973 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z5517 u117 117),Z1834,Z1834⟩,⟨(R u99 Z2655 99),(R Z6016 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3863,(R Z7049 u108 108),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,Z7057,(R u1 Z7 1)⟩,⟨Z907,(R Z4980 u78 78),Z907,Z907⟩,⟨(R u99 Z1845 99),Z5525,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2666,Z6026,Z2666,Z2666⟩⟩,⟨⟨Z270,Z4400,(R (R Z7483 u16 16) u108 108),Z270⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨Z2031,Z5615,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6226,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z470,Z4774,Z470,Z470⟩,⟨Z1322,Z5353,Z1322,Z1322⟩,⟨Z2245,Z5708,Z2245,Z2245⟩,⟨Z3380,(R Z6434 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z647 u78 78),Z4860,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z5441,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),(R Z5816 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3619,(R Z6744 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4068 u78 78),(R Z7124 u108 108),(R u65 Z32 65)⟩,⟨Z961,(R Z5005 u78 78),Z961,Z961⟩,⟨Z1893,Z5545,Z1893,Z1893⟩,⟨(R u84 Z2712 84),Z6070,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4504 u56 56) u120 120),(R Z7727 u108 108),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5271,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2077 u120 120),(R Z5639 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3069 u127 127),Z6288,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z517,Z4793,Z517,Z517⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5376,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2261,Z5741,Z2261,Z2261⟩,⟨Z3439,Z6488,Z3439,Z3439⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4881,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1734,(R (R Z5461 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2502 u108 108),(R (R Z5844 u56 56) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3716,(R Z6874 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R Z7223 u108 108),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5030 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1937,(R (R Z5569 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2839,Z6124,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),(R Z4648 u127 127),(R Z7850 u108 108),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),Z5663,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R (R Z6334 u16 16) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,Z4814,Z548,Z548⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5402 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2345,(R (R Z5765 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3500,Z6610,Z3500,Z3500⟩⟩,⟨⟨(R Z807 u78 78),(R Z4903 u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1757,(R (R Z5485 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2564,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2564,Z2564⟩,⟨Z3763,Z6898,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4316,(R Z7339 u108 108),(R Z165 u20 20)⟩,⟨(R Z1073 u117 117),(R (R Z5056 u78 78) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),Z5588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6174 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5330,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u108 108),Z5685,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,Z6384,Z3323,Z3323⟩⟩,⟨⟨(R u92 Z589 92),Z4836,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u31 Z1559 31),Z5423,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2409,Z5790,Z2409,Z2409⟩,⟨Z3563,Z6688,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R Z4961 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5505 u117 117) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2620,Z5980,Z2620,Z2620⟩,⟨Z3830,(R Z7023 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R Z7070 u16 16),(R u1 Z15 1)⟩,⟨Z917,(R Z4984 u78 78),Z917,Z917⟩,⟨(R u99 Z1851 99),Z5532,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2680,Z6036,Z2680,Z2680⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4411 u56 56) u120 120),(R Z7553 u108 108),(R Z295 u78 78)⟩,⟨(R Z1125 u118 118),Z5247,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,(R Z5621 u117 117),Z2052,Z2052⟩,⟨(R u57 Z3019 57),(R Z6236 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z482,(R (R Z4781 u56 56) u120 120),Z482,Z482⟩,⟨Z1355,(R (R Z5360 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2249,Z5715,Z2249,Z2249⟩,⟨Z3386,Z6442,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4865 u56 56) u120 120),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),(R (R Z5825 u56 56) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3663,(R Z6775 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4101 u78 78),(R Z7163 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),(R Z5012 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1902,Z5551,Z1902,Z1902⟩,⟨(R u54 Z2726 54),(R Z6086 u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z326 71),Z4556,(R Z7812 u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R (R Z5644 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6298 u16 16),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z523,(R Z4798 u127 127),Z523,Z523⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5381 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2295,(R Z5746 u127 127),Z2295,Z2295⟩,⟨Z3446,Z6512,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4886 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R Z5469 u117 117),Z1741,Z1741⟩,⟨Z2507,(R Z5852 u127 127),Z2507,Z2507⟩,⟨Z3733,(R Z6879 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R Z7283 u108 108),(R u65 Z69 65)⟩,⟨Z1023,(R Z5037 u78 78),Z1023,Z1023⟩,⟨Z1957,(R (R Z5574 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6146,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4684 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2140,(R (R Z5669 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u126 Z3209 126),(R Z6342 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4819,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1498,(R Z5407 u127 127),Z1498,Z1498⟩,⟨(R u126 Z2380 126),(R (R Z5771 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z6628,Z3506,Z3506⟩⟩,⟨⟨Z811,(R Z4939 u78 78),Z811,Z811⟩,⟨Z1761,(R (R Z5491 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u54 Z2579 54),Z5956,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3789,(R Z6917 u16 16),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4355 u117 117),(R Z7392 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5204 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6182,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4738 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5338,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z5690 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3337,Z6394,Z3337,Z3337⟩⟩,⟨⟨Z603,Z4840,Z603,Z603⟩,⟨(R u31 Z1566 31),(R Z5427 u117 117),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2417,Z5796,Z2417,Z2417⟩,⟨Z3570,(R Z6698 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z882,(R (R Z4965 u78 78) u127 127),Z882,Z882⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5509,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2642 99),Z5988,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3840,(R Z7031 u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R Z7080 u16 16),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R Z4989 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1860,Z5536,Z1860,Z1860⟩,⟨Z2695,Z6046,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z304 7),Z4416,(R Z7619 u108 108),(R u7 Z304 7)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R Z2056 u56 56),(R (R Z5629 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3029 57),Z6252,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z489 u78 78),Z4785,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 Z1370 92),Z5366,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2253,(R (R Z5729 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3424,Z6452,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4870,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5451 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3689,(R Z6802 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4117 u78 78) u127 127),(R Z7173 u16 16),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5017 u78 78) u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1923 u117 117),(R Z5558 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6100,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4596,(R Z7838 u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),(R Z5294 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u92 Z3115 92),(R Z6306 u16 16),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z535,Z4802,Z535,Z535⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5388,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5750 u56 56) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,(R Z6520 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z790,(R (R Z4891 u56 56) u120 120),Z790,Z790⟩,⟨Z1749,Z5475,Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3741,Z6887,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,(R Z7293 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5042 u78 78),Z1046,Z1046⟩,⟨Z1968,(R Z5580 u127 127),Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6154 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5319,Z1235,Z1235⟩,⟨(R Z2160 u58 58),Z5673,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3302 126),Z6352,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z574,Z4824,Z574,Z574⟩,⟨(R u126 Z1535 126),(R (R Z5415 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z5777,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z6664,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R Z4946 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1793 99),(R (R Z5496 u56 56) u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2596,Z5964,Z2596,Z2596⟩,⟨Z3805,(R Z6928 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4368 u127 127),(R Z7418 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5218 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2013 71),Z5603,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6192,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,(R Z4744 u78 78),Z436,Z436⟩,⟨Z1282,Z5342,Z1282,Z1282⟩,⟨(R u99 Z2226 99),(R (R Z5695 u56 56) u120 120),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3353,Z6404,Z3353,Z3353⟩⟩,⟨⟨Z615,(R (R Z4846 u56 56) u120 120),Z615,Z615⟩,⟨(R u31 Z1579 31),Z5432,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2425,(R Z5803 u117 117),Z2425,Z2425⟩,⟨Z3608,Z6706,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z891 84),(R Z4969 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,Z5513,Z1831,Z1831⟩,⟨(R u99 Z2647 99),Z6010,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3860,(R Z7038 u16 16),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4039 u56 56) u120 120),Z7095,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z4996 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z5540,Z1879,Z1879⟩,⟨(R u84 Z2702 84),Z6054,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4455 u117 117),(R Z7682 u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,(R Z5634 u117 117),Z2067,Z2067⟩,⟨(R u121 Z3048 121),Z6276,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4789,Z493,Z493⟩,⟨(R Z1393 u95 95),(R Z5372 u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2257,(R (R Z5735 u56 56) u120 120),Z2257,Z2257⟩,⟨Z3430,(R Z6478 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4875 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨Z2484,(R Z5837 u127 127),Z2484,Z2484⟩,⟨Z3708,(R Z6859 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4197,(R Z7190 u16 16),(R u1 Z45 1)⟩,⟨(R u84 Z1009 84),(R Z5023 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1928,(R (R Z5563 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6112 u16 16),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4636 u117 117),(R Z7844 u108 108),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R (R Z5300 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z5656,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R Z6326 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4809 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u92 Z1443 92),Z5397,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2334,Z5755,Z2334,Z2334⟩,⟨Z3489,Z6530,Z3489,Z3489⟩⟩,⟨⟨Z803,(R Z4899 u117 117),Z803,Z803⟩,⟨Z1753,(R Z5480 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,Z6893,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4303 u56 56) u120 120),Z7308,Z159⟩,⟨Z1051,(R (R Z5050 u78 78) u127 127),Z1051,Z1051⟩,⟨(R Z1975 u118 118),(R (R Z5584 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2946 57),Z6164,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4721 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5325,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2171,Z5678,Z2171,Z2171⟩,⟨Z3317,Z6360,Z3317,Z3317⟩⟩,⟨⟨(R u92 Z580 92),Z4830,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u31 Z1555 31),Z5419,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2404,(R (R Z5785 u117 117) u127 127),Z2404,Z2404⟩,⟨Z3547,(R Z6674 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),(R Z4952 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1799 99),(R (R Z5500 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2610,(R Z5972 u16 16),Z2610,Z2610⟩,⟨Z3822,(R Z6967 u108 108),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z247,Z4384,(R (R Z7464 u16 16) u108 108),Z247⟩,⟨Z1104,Z5224,Z1104,Z1104⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5609,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2962 121),Z6216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,(R (R (R Z4748 u56 56) u78 78) u120 120),Z453,Z453⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5349 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2235 99),(R Z5703 u117 117),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3372,Z6426,Z3372,Z3372⟩⟩,⟨⟨Z637,Z4853,Z637,Z637⟩,⟨(R u92 Z1649 92),Z5436,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2432,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2432,Z2432⟩,⟨Z3613,Z6713,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1835,(R (R Z5518 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u99 Z2656 99),Z6018,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3864,Z7052,Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35415 ok35415)
